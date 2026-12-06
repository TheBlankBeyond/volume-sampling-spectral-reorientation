import VolumePaper.DiffuseTree
import VolumePaper.DiffuseTrace

namespace VolumePaper.Diffuse
open Matrix Finset VolumePaper.Model
open scoped BigOperators
noncomputable section

private theorem restrict_sum {n : ℕ} (I : Finset (Fin n)) (f : Fin n → ℝ)
    (h : ∀ i ∉ I, f i=0) : ∑ i, f i = ∑ i : I, f i := by
  rw [sum_coe_sort,Finset.sum_subset (subset_univ I) (fun i _ hi => h i hi)]

private theorem lower_for_subset {n : ℕ} (ev : Fin (n+2) → ℝ) (he : ∀ i, 0<ev i) (hs : Antitone ev)
    (O : Square (n+2)) (ho : Orthogonal O)
    (protect : ∀ w, ((∑ i : Fin (n+1),ev i.succ)+ev 1)*(coord O w 0)^2 ≤
      count w * energy (fun i => ev i.succ) O w (ev 1))
    (I : Finset (Fin (n+2))) (D : ℝ)
    (hD : D=(∑ i : Fin (n+1),ev i.succ)-((I.card:ℝ)-1)*ev 1) (hd : 0<D) :
    D+(ev 0-ev 1)*D/((I.card:ℝ)*ev 0+D) ≤ residual (orientation ev O) I := by
  classical
  let a := ev 0
  let b := ev 1
  let T := ∑ i : Fin (n+1), ev i.succ
  let k := (I.card : ℝ)
  let Q := principal (orientation ev O) I
  let C := rows O I
  let v := fun i : I => O i 0
  let z := Q⁻¹ *ᵥ v
  let w := fun i : Fin (n+2) => if h : i ∈ I then z ⟨i,h⟩ else 0
  let g := inverseInfluence ev O I
  have hK := VolumePaper.PairTail.orientation_posDef ev he O ho
  have hQ : Q.PosDef := hK.submatrix Subtype.val_injective
  have hu := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  have hqz : Q *ᵥ z = v := by dsimp only [z]; rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ hu,one_mulVec]
  have Hcoord (j : Fin (n+2)) : coord O w j = (Cᵀ *ᵥ z) j := by
    unfold coord
    rw [restrict_sum I _ (by intro i hi; simp [w,hi])]
    apply sum_congr rfl
    intro i _
    simp [w,C,rows]
  have Hg : coord O w 0 = g 0 := by
    rw [Hcoord]; dsimp only [g]; rw [inverseInfluence_dot]
    rfl
  have HC : count w ≤ k := by
    unfold count
    rw [restrict_sum I _ (by intro i hi; simp [w,hi])]
    calc
      _ ≤ ∑ _ : I, (1 : ℝ) := sum_le_sum (fun i _ => by split <;> norm_num)
      _ = k := by simp [k]
  have wt : ∑ j, ev j*(coord O w j)^2 = g 0 := by
    have form : z ⬝ᵥ (Q *ᵥ z) = ∑ j, ev j*((Cᵀ *ᵥ z) j)^2 := by
      change z ⬝ᵥ (principal (orientation ev O) I *ᵥ z) = _
      rw [principal_as_factor,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec]
      change (z ᵥ* C) ⬝ᵥ (diagonal ev *ᵥ (Cᵀ *ᵥ z)) = _
      rw [← mulVec_transpose]
      unfold dotProduct
      apply sum_congr rfl
      intro i _
      rw [mulVec_diagonal]
      ring
    simp only [Hcoord,← form,hqz]
    dsimp only [g]; rw [inverseInfluence_dot, dotProduct_comm]
  have ha : 0<a := he _
  have hb : 0<b := he _
  have hab : b≤a := hs (Fin.zero_le _)
  have hkn : 0≤k := by dsimp [k]; positivity
  have hd' : 0<k*a+D := add_pos_of_nonneg_of_pos (mul_nonneg hkn ha.le) hd
  have eNon : 0 ≤ energy (fun i => ev i.succ) O w b :=
    add_nonneg (mul_nonneg hb.le (sq_nonneg _)) (sum_nonneg (fun i _ => mul_nonneg (he _).le (sq_nonneg _)))
  have HH := (protect w).trans (mul_le_mul_of_nonneg_right HC eNon)
  rw [Fin.sum_univ_succ (n := n+1),Hg] at wt
  change a*(g 0)^2 + _ = _ at wt
  have eEq : energy (fun i => ev i.succ) O w b = g 0-(a-b)*(g 0)^2 := by
    unfold energy
    rw [Hg]; linarith only [wt]
  change (T+b)*(coord O w 0)^2 ≤ k*energy _ _ _ b at HH
  rw [Hg,eEq] at HH
  change D=T-(k-1)*b at hD
  obtain ⟨hg,hk,htrace⟩ := physical_influences ev he O ho I
  have G : g 0 ≤ k/(k*a+D) := by
    apply (le_div_iff₀ hd').2
    by_cases hz : g 0=0
    · simpa [hz] using hkn
    have hp := lt_of_le_of_ne (hg 0) (Ne.symm hz)
    by_contra! bad
    nlinarith only [mul_pos hp (sub_pos.mpr bad),
      congrArg (fun x : ℝ => x*(g 0)^2) hD,HH]
  have cap := sum_le_sum (s := (univ : Finset (Fin (n+1)))) (fun i _ =>
    mul_le_mul_of_nonneg_right (hs (show (1:Fin (n+2)) ≤ i.succ from Fin.succ_le_succ_iff.mpr (Fin.zero_le i)))
      (mul_nonneg (he i.succ).le (hg i.succ)))
  change (∑ i : Fin (n+1), ev i.succ*(ev i.succ*g i.succ)) ≤
    ∑ i : Fin (n+1), b*(ev i.succ*g i.succ) at cap
  rw [← mul_sum] at cap
  rw [Fin.sum_univ_succ (n := n+1)] at hk
  change a*g 0+_ = k at hk
  rw [htrace,Fin.sum_univ_succ (n := n+1),Fin.sum_univ_succ (n := n+1)]
  change D+(a-b)*D/(k*a+D) ≤ a+T-(a*(a*g 0)+_)
  have cap' : D + (a-b) - (a-b)*a*(g 0) ≤ a+T-(a*(a*g 0)+
      ∑ i : Fin (n+1), ev i.succ*(ev i.succ*g i.succ)) := by
    nlinarith only [cap,congrArg (fun z : ℝ => b*z) hk,hD]
  apply le_trans _ cap'
  have lower := mul_le_mul_of_nonneg_left G (mul_nonneg (sub_nonneg.mpr hab) ha.le)
  have eq : D+(a-b)*D/(k*a+D) = D+(a-b)-(a-b)*a*(k/(k*a+D)) := by
    field_simp; ring
  rw [eq]
  linarith

private theorem subset_nonempty {n k : ℕ} (h : k≤n) :
    ∃ I : Finset (Fin n), I.card=k := by
  obtain ⟨I,hi⟩ := powersetCard_nonempty.mpr (show k≤(univ : Finset (Fin n)).card by simpa using h)
  exact ⟨I,(mem_powersetCard.mp hi).2⟩

theorem x_nonneg {n k : ℕ} (ev : Fin n → ℝ) (he : ∀ i, 0<ev i) :
    0 ≤ x ev k := by
  unfold x
  apply Real.sSup_nonneg
  rintro r ⟨O,ho,rfl⟩
  apply Real.sInf_nonneg
  rintro r ⟨I,_,rfl⟩
  exact (((VolumePaper.PairTail.orientation_posDef ev he O ho).inv.submatrix
    (Subtype.val_injective (p := fun i => i ∈ Iᶜ))).inv).posSemidef.trace_nonneg

/-- Physical lower bound for the adversary's optimal subset residual. -/
theorem diffuse_numerator {n k : ℕ} (hk : k<n+2) (ev : Fin (n+2) → ℝ)
    (he : ∀ i, 0<ev i) (hs : Antitone ev) (D : ℝ)
    (hD : D = (∑ i : Fin (n+1), ev i.succ)-((k:ℝ)-1)*ev 1) (hd : 0<D) :
    D+(ev 0-ev 1)*D/((k:ℝ)*ev 0+D) ≤ x ev k := by
  classical
  obtain ⟨O,ho,H⟩ := protective_orientation (n+1) (fun i => ev i.succ)
    (fun i => he _) (fun _ _ h => hs (Fin.succ_le_succ_iff.mpr h))
  obtain ⟨I,hi⟩ := subset_nonempty hk.le
  unfold x
  have hbd : BddAbove {r | ∃ V : Square (n+2), Orthogonal V ∧
      r = sInf {z | ∃ J : Finset (Fin (n+2)), J.card=k ∧ z=residual (orientation ev V) J}} := by
    refine ⟨∑ j, ev j,?_⟩
    rintro r ⟨V,hV,rfl⟩
    have ⟨hn,_,hr⟩ := physical_influences ev he V hV I
    apply le_trans (b := residual (orientation ev V) I)
    · apply csInf_le
      · apply (Set.finite_range (fun J : Finset (Fin (n+2)) => residual (orientation ev V) J)).bddBelow.mono
        rintro _ ⟨J,_,rfl⟩
        exact ⟨J,rfl⟩
      · exact ⟨I,hi,rfl⟩
    · rw [hr]
      exact sub_le_self _ (sum_nonneg (fun j _ => mul_nonneg (he _).le (mul_nonneg (he _).le (hn _))))
  apply le_trans (b := sInf {z | ∃ J : Finset (Fin (n+2)), J.card=k ∧ z=residual (orientation ev O) J}) _ (le_csSup hbd ⟨O,ho,rfl⟩)
  apply le_csInf
  · exact ⟨_,I,hi,rfl⟩
  rintro _ ⟨J,hJ,rfl⟩
  simpa only [hJ] using lower_for_subset ev he hs O ho
    (fun w => H w (ev 1) (he _).le (fun i => hs (show (1:Fin (n+2)) ≤ i.succ from Fin.succ_le_succ_iff.mpr (Fin.zero_le i))))
    J D (by simpa only [hJ] using hD) hd

end
end VolumePaper.Diffuse
