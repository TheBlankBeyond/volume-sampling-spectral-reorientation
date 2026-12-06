import VolumePaper.DetFourConditioning
import VolumePaper.DetFourOptimizer
import VolumePaper.DetFourProjection

namespace VolumePaper.DetFour
open VolumePaper.Model Matrix Finset
open scoped BigOperators
noncomputable section

theorem maximum_pos {n d : ℕ} (hd : 0<d) (hdn : d≤n) : 0 < maximum n d := by
  obtain ⟨X,hX⟩ := ProjectorLimit.exists_parseval hdn
  obtain ⟨J,hJ,hp⟩ := ProjectorLimit.parseval_hasBasis X hX
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<J.card by omega)
  let H := J.erase i
  let g (j : Fin n) : ℝ := if j=i then 1 else 0
  have hc : contract (mass X) g H = mass X J := by
    rw [contract,sum_eq_single i]
    · simp [g,flatten,H,insert_erase hi]
    · intro j _ hji
      simp [g,hji]
    · simp
  have hH : H ∈ layer n (d-1) := by simp [H,card_erase_of_mem hi,hJ]
  have hnum : 0 < rayNumerator d (mass X) g :=
    (sq_pos_of_ne_zero (by rw [hc]; exact hp)).trans_le
      (single_le_sum (f:=fun S => contract (mass X) g S ^ 2) (fun _ _ => sq_nonneg _) hH)
  have hraw := raw_homogeneous hd hdn X g
  have hg : sizeSq g=1 := by simp [sizeSq,g,ite_pow]
  rw [hg,mul_one] at hraw
  exact pos_of_mul_pos_left (hnum.trans_le hraw)
    (show 0≤(d:ℝ)*energy d (mass X) from mul_nonneg (by positivity) (normalizer_pos _ hX).le)

theorem sum_site_energy {n : ℕ} (d : ℕ) (p : Labels n → ℝ) :
    ∑ i, siteEnergy d p i = (d : ℝ) * energy d p := by
  unfold siteEnergy energy
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro J hJ
  simp [mem_layer.mp hJ]

theorem adjoint_mem {n d : ℕ} (X : RMat n (d+1)) (f : Fin n → ℝ) :
    adjointSlot (d+1) (mass X) f ∈ quadratics X := by
  have he : adjointSlot (d+1) (mass X) f =
      ∑ H ∈ layer n d, contract (mass X) f H • (fun i => flatten (mass X) i H) := by
    ext i
    simp [adjointSlot,Finset.sum_apply,mul_comm]
  rw [he]
  exact (quadratics X).sum_mem fun H hH => (quadratics X).smul_mem _
    (flatten_mem_quadratics X H (mem_layer.mp hH))

theorem conditional_bound {n d : ℕ} (hd : 0<d) (hdn : d≤n) (X : RMat (n+1) (d+1))
    (i : Fin (n+1)) (hp : 0<siteEnergy (d+1) (mass X) i) (g : Fin (n+1) → ℝ) :
    siteTail (d+1) (mass X) g i ≤
      maximum n d * (d * siteEnergy (d+1) (mass X) i) * sizeSq g := by
  obtain ⟨Y,c,hc,hY⟩ := physical_slice X i hp
  let p := mass X ∘ attachSite i
  let f := g ∘ i.succAbove
  have hmax := raw_homogeneous hd hdn Y f
  obtain ⟨he,hr⟩ := common_scale hd p (mass Y) c hY f
  rw [hr,he] at hmax
  rw [site_tail_eq hd,site_energy_eq]
  change rayNumerator d p f ≤ maximum n d * (d * energy d p) * sizeSq g
  have hbase : rayNumerator d p f ≤ maximum n d * (d * energy d p) * sizeSq f := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hc)).mp
    convert hmax using 1 <;> ring
  apply hbase.trans
  apply mul_le_mul_of_nonneg_left
  · unfold sizeSq
    rw [Fin.sum_univ_succAbove (fun j => g j^2) i]
    exact le_add_of_nonneg_left (sq_nonneg _)
  · exact mul_nonneg (maximum_pos hd hdn).le (mul_nonneg (by positivity)
      (sum_nonneg (fun _ _ => sq_nonneg _)))

theorem projected_tail_bound {n d : ℕ} (hd : 0<d) (hdn : d≤n) (X : RMat (n+1) (d+1))
    (f : Fin (n+1) → ℝ) (hmem : f ∈ quadratics X) (hu : sizeSq f=1)
    (i : Fin (n+1)) (hp : 0<siteEnergy (d+1) (mass X) i) (w : Fin (n+1) → ℝ)
    (hrep : ∀ x ∈ quadratics X, (∑ j, w j*x j)=x i)
    (hsq : (∑ j, w j^2)=w i) (hi : 0<w i) :
    siteTail (d+1) (mass X) f i ≤
      maximum n d * (d * siteEnergy (d+1) (mass X) i) * (1-f i^2/w i) := by
  let g (j) := f j - (f i/w i)*w j
  have hs : sizeSq g = 1-f i^2/w i := by
    simpa only [sizeSq,g,show (∑ j, f j^2)=1 from hu] using
      residual_projection w f i hi (hrep f hmem) hsq
  have he : siteTail (d+1) (mass X) g i = siteTail (d+1) (mass X) f i := by
    unfold siteTail
    apply sum_congr rfl
    intro H hH
    by_cases h : i ∈ H
    · simp only [h,if_true]
      congr 1
      unfold contract
      simp only [g,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
      have hc := hrep _ (flatten_mem_quadratics X H (by simpa using mem_layer.mp hH))
      simp only [flatten,h,if_true] at hc
      change (∑ j, w j*flatten (mass X) j H) = 0 at hc
      rw [hc,mul_zero,sub_zero]
    · simp [h]
  simpa only [he,hs] using conditional_bound hd hdn X i hp g

end
end VolumePaper.DetFour

