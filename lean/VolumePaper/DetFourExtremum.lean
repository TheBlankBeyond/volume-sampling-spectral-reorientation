import VolumePaper.DetFourScaling

namespace VolumePaper.DetFour
open VolumePaper.Model VolumePaper.Ridge Matrix Finset
open scoped BigOperators
noncomputable section

def unitVectors (n : ℕ) : Set (Fin n → ℝ) := {f | ∑ i, f i ^ 2 = 1}

def quotient {n : ℕ} (d : ℕ) (p : Labels n → ℝ) (f : Fin n → ℝ) : ℝ :=
  rayNumerator d p f / (d * energy d p)

private theorem compact_vectors (n : ℕ) : IsCompact (unitVectors n) := by
  apply (isCompact_Icc (a := (fun _: Fin n => (-1:ℝ))) (b := fun _ => 1)).of_isClosed_subset
  · apply isClosed_eq _ continuous_const
    exact continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)
  · intro f hf
    have hu : ∑ j, f j ^ 2 = 1 := hf
    have h (i) : f i ^ 2 ≤ 1 := by
      rw [← hu]
      exact single_le_sum (s:=univ) (f:=fun j => f j^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    exact ⟨fun i => by nlinarith [h i],fun i => by nlinarith [h i]⟩

theorem continuous_mass {n d : ℕ} (J : Labels n) : Continuous (fun X : RMat n d => mass X J) := by
  have hr : Continuous (fun X : RMat n d => rows X J) :=
    continuous_matrix fun i j => continuous_apply_apply (i:Fin n) j
  exact (hr.matrix_mul hr.matrix_transpose).matrix_det

private theorem continuous_quotient {n d : ℕ} (hd : 0 < d) :
    ContinuousOn (fun z : RMat n d × (Fin n → ℝ) => quotient d (mass z.1) z.2)
      ({U | Parseval U} ×ˢ unitVectors n) := by
  unfold quotient
  apply ContinuousOn.div
  · apply Continuous.continuousOn
    apply continuous_finsetSum
    intro H _
    apply Continuous.pow
    apply continuous_finsetSum
    intro i _
    apply Continuous.mul ((continuous_apply i).comp continuous_snd)
    by_cases hi : i ∈ H
    · simp only [flatten,hi,if_true]
      exact continuous_const
    · simp only [flatten,hi,if_false]
      exact (continuous_mass (insert i H)).comp continuous_fst
  · exact (continuous_const.mul (continuous_finsetSum _ (fun J _ =>
      ((continuous_mass J).comp continuous_fst).pow 2))).continuousOn
  · intro z hz
    exact mul_ne_zero (by exact_mod_cast hd.ne') (normalizer_pos z.1 hz.1).ne'

theorem exists_max_quotient {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    ∃ (U : RMat n d) (f : Fin n → ℝ), Parseval U ∧ f ∈ unitVectors n ∧
      ∀ (V : RMat n d) (g : Fin n → ℝ), Parseval V → g ∈ unitVectors n →
      quotient d (mass V) g ≤ quotient d (mass U) f := by
  obtain ⟨V,hV⟩ := ProjectorLimit.exists_parseval hdn
  let i : Fin n := ⟨0,by omega⟩
  have hf : (fun j : Fin n => if j=i then (1:ℝ) else 0) ∈ unitVectors n := by
    change ∑ j, (if j = i then (1:ℝ) else 0)^2 = 1
    simp [ite_pow]
  obtain ⟨⟨U,f⟩,hm,hmax⟩ := ((ProjectorLimit.compact_parseval n d).prod (compact_vectors n)).exists_isMaxOn
    ⟨⟨V,_⟩,hV,hf⟩ (continuous_quotient hd)
  exact ⟨U,f,hm.1,hm.2,fun V g hV hg => hmax (a:=⟨V,g⟩) ⟨hV,hg⟩⟩

theorem common_scale {n : ℕ} {d : ℕ} (hd : 0 < d) (p q : Labels n → ℝ) (c : ℝ)
    (hc : ∀ J ∈ layer n d, q J=c*p J) (f : Fin n → ℝ) :
    energy d q = c^2 * energy d p ∧ rayNumerator d q f = c^2 * rayNumerator d p f := by
  constructor
  · unfold energy
    rw [mul_sum]
    exact sum_congr rfl (fun J hJ => by rw [hc J hJ,mul_pow])
  · unfold rayNumerator
    rw [mul_sum]
    apply sum_congr rfl
    intro H hH
    rw [← mul_pow]
    congr 1
    unfold contract
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ H
    · simp [flatten,hi]
    · have hcard := mem_layer.mp hH
      have hj : insert i H ∈ layer n d := by
        rw [mem_layer,card_insert_of_notMem hi]; omega
      rw [flatten,if_neg hi,flatten,if_neg hi,hc _ hj]; ring

private theorem sum_mass {n d : ℕ} (X : RMat n d) :
    (X.transpose * X).det = ∑ J ∈ layer n d, mass X J := by
  have h := minorSum_weighted_gram X (fun _ => 1) d
  simp only [diagonal_one,Matrix.mul_one,prod_const_one,one_mul] at h
  rw [← minorSum_top]
  simpa only [Fintype.card_fin] using h

/-- Passing from Parseval to arbitrary physical inputs does not change the
extremal Rayleigh inequality; deficient inputs have zero amplitude. -/
theorem raw_bound {n d : ℕ} (hd : 0<d) (a : ℝ) (f : Fin n → ℝ)
    (h : ∀ V : RMat n d, Parseval V → quotient d (mass V) f ≤ a) (X : RMat n d) :
    rayNumerator d (mass X) f ≤ a * (d * energy d (mass X)) := by
  by_cases hz : (X.transpose * X).det = 0
  · have hs := sum_mass X
    rw [hz] at hs
    have hm (J) (hJ : J ∈ layer n d) : mass X J = 0 := by
      apply le_antisymm _ (ProjectorLimit.gram_posSemidef X J).det_nonneg
      rw [hs]
      exact single_le_sum (fun S _ => (ProjectorLimit.gram_posSemidef X S).det_nonneg) hJ
    obtain ⟨he,hr⟩ := common_scale hd (mass X) (mass X) 0 (fun J hJ => by simp [hm J hJ]) f
    simp only [zero_pow (by decide : 2≠0),zero_mul] at he hr
    simp [he,hr]
  · obtain ⟨T,hT,hV⟩ := whiten X hz
    have hb := (div_le_iff₀ (show 0<(d:ℝ)*energy d (mass (X*T)) from
      mul_pos (by exact_mod_cast hd) (normalizer_pos _ hV))).mp (h _ hV)
    obtain ⟨he,hr⟩ := common_scale hd (mass X) (mass (X*T)) (T.det^2)
      (fun J hJ => by rw [mass_mul_right X T J (mem_layer.mp hJ),mul_comm]) f
    rw [hr,he] at hb
    apply (mul_le_mul_iff_right₀ (sq_pos_of_ne_zero (pow_ne_zero 2 hT))).mp
    convert hb using 1 <;> ring

end
end VolumePaper.DetFour

