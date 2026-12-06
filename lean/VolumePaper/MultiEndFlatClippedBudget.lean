import VolumePaper.MultiEndFlatSpectrumBudget
import VolumePaper.MultiEndPhysicalAnisotropicRidge

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

/-- Convert the actual physical inverse of the flat repetition construction
to the weighted regularized Haar trace, with explicit redundancy charges. -/
theorem flat_clipped_budget {n N k : ℕ} (np : 0<N) (nr : N<n) (kn : k≤n)
    (v : Fin n→ℝ) (vp : ∀j,0<v j) (P : Finset (Fin n)) (fit : P.card≤N)
    (U : RMat N P.card) (pu : Parseval U) (w : Fin P.card→ℝ) (wp : ∀i,0<w i)
    (strong : ∀i,w i≤v (P.equivFin.symm i).val)
    {a c S d D u : ℝ} (ap : 0<a) (cn : 0≤c) (dp : 0<d) (more : d≤D) (up : 0<u)
    (weak : ∀i∉P,(v i)⁻¹≤c) (total : (∑i∈Pᶜ,(v i)⁻¹)≤S)
    (pop : a≤(N:ℝ)*(((n-N)/N+1:ℕ):ℝ)) (price : (N:ℝ)*c+2*(S+N*c)≤d)
    (cap : ∀i,D*w i≤u) :
    ∃s : ℕ,s≤n-k ∧ ((n-k:ℕ):ℝ)-s≤2*d*(x v k/a) ∧ ∃g : Fin s ↪ Fin N,
      let X := sqrt (N:ℝ) • U.submatrix g id
      (∑i,w i*(Xᵀ*X+u • (1 : Square P.card))⁻¹ i i)+((s:ℝ)-P.card)/D≤x v k/a := by
  classical
  obtain ⟨s,sz,debit,g,trace⟩ := flat_original_budget np nr kn v vp P fit U pu ap cn dp weak total pop price
  refine ⟨s,sz,debit,g,?_⟩
  let X := sqrt (N:ℝ) • U.submatrix g id
  let T := diagonal (fun i=>(sqrt (w i))⁻¹)
  let b (i : Fin P.card) := v (P.equivFin.symm i).val
  let B := X*diagonal (fun i=>(b i)⁻¹)*Xᵀ
  have beq : ((N:ℝ) • (U*diagonal (fun i=>(b i)⁻¹)*Uᵀ)).submatrix g g=B := by
    ext i j
    simp only [B,X,Matrix.smul_mul,transpose_smul,Matrix.mul_smul,Matrix.smul_apply,Matrix.submatrix_apply,
      smul_eq_mul]
    rw [←mul_assoc,←sq,sq_sqrt (Nat.cast_nonneg N)]
    congr 1
  have base : (D • (1 : Square s)+B)⁻¹.trace≤x v k/a := by
    have h := trace D more
    change (D • (1 : Square s)+((N:ℝ) • (U*diagonal (fun i=>(b i)⁻¹)*Uᵀ)).submatrix g g)⁻¹.trace≤_ at h
    rwa [beq] at h
  have Dp := dp.trans_le more
  have low : (D • (1 : Square s)+B).PosDef := (Matrix.PosDef.one.smul Dp).add_posSemidef
    ((posSemidef_diagonal_iff.mpr (fun i=>(inv_pos.mpr (vp (P.equivFin.symm i).val)).le)).mul_mul_conjTranspose_same X)
  have high : (D • (1 : Square s)+(X*T)*(X*T)ᵀ).PosDef := (Matrix.PosDef.one.smul Dp).add_posSemidef
    (posSemidef_self_mul_conjTranspose (X*T))
  have gap : ((D • (1 : Square s)+(X*T)*(X*T)ᵀ)-(D • 1+B)).PosSemidef := by
    rw [add_sub_add_left_eq_sub]
    exact clipped_signal_gap X w b wp strong
  have diff := (inverse_difference_psd low high gap).trace_nonneg
  rw [trace_sub] at diff
  exact (physical_anisotropic_ridge X w wp Dp up cap).trans ((sub_nonneg.mp diff).trans base)

#print axioms flat_clipped_budget
end VolumePaper.MultiEnd
