import VolumePaper.MultiEndPosterior

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- Exact tail sum after k measurements, in all dimensions, including an
empty set of tail ranks strictly beyond k. -/
theorem physical_tail_plus_head_all {h k m : ℕ} (v : Fin (h+m) → ℝ)
    (hv : ∀ i,0<v i) (hs : Antitone v) (O : Square (h+m)) (hO : Orthogonal O)
    (I : Finset (Fin (h+m))) (hI : I.card=k) :
    let K := orientation v O
    let Z := Oᵀ*inclusion I
    let H := Z*(principal K I)⁻¹*Zᵀ
    (∑ i : Fin h,v (i.castAdd m)*(1-v (i.castAdd m)*H (i.castAdd m) (i.castAdd m))) +
      (∑ j : Fin m,if k≤j.val then v (j.natAdd h) else 0) ≤ residual K I := by
  by_cases hk : k≤m
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
    have eq : (∑ j : Fin (k+t),if k≤j.val then v (j.natAdd h) else 0) =
        ∑ i : Fin t,v ((i.natAdd k).natAdd h) := by
      rw [Fin.sum_univ_add]
      simp [Fin.val_natAdd,Fin.val_castAdd,fun i : Fin k => Nat.not_le.mpr i.isLt]
    dsimp only
    rw [eq]
    exact physical_tail_plus_head v hv hs O hO I hI
  · let K := orientation v O
    let Z := Oᵀ*inclusion I
    let H := Z*(principal K I)⁻¹*Zᵀ
    let d i := v i * H i i
    obtain ⟨bounds,_,formula⟩ := physical_explained_diagonal v hv O hO I
    change ∀ i,0≤d i ∧ d i≤1 at bounds
    change residual K I = ∑ i,v i*(1-d i) at formula
    have eq : (∑ j : Fin m,if k≤j.val then v (j.natAdd h) else 0)=0 := by
      apply sum_eq_zero
      intro j _
      rw [if_neg (by have := j.isLt; omega)]
    change (∑ i : Fin h,v (i.castAdd m)*(1-d (i.castAdd m)))+_ ≤ residual K I
    rw [eq,add_zero,formula,Fin.sum_univ_add]
    exact le_add_of_nonneg_right (sum_nonneg (fun j _ => mul_nonneg (hv _).le
      (sub_nonneg.mpr (bounds _).2)))
#print axioms physical_tail_plus_head_all
end VolumePaper.MultiEnd
