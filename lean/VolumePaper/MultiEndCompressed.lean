import VolumePaper.MultiEndInverse
import VolumePaper.MultiEndOrder

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- An orientation with the prescribed positive eigenvalues that protects
every physical omitted-coordinate selection at once. The rescaled Gram
contains the actual selected rows of the strong frame, and the two constants
bound the actual row scales from below and above. -/
theorem inverse_scaled_selection {s k : ℕ} (v : Fin (s+k) → ℝ) (hv : ∀ i,0<v i)
    (U : RMat (s+k) s) (hU : Parseval U) {w c : ℝ} (hw : 0≤w) (hc : 0≤c)
    (hstrong : ∀ j : Fin s, (v (j.castAdd k))⁻¹ ≤ w)
    (hweak : ∀ j : Fin k, (v (j.natAdd s))⁻¹ ≤ c) :
    ∃ O : Square (s+k), Orthogonal O ∧ (∀ i j, O i (j.castAdd k) = U i j) ∧
    ∀ (J : Finset (Fin (s+k))) (q : J → ℝ) (a D : ℝ), 0≤a → 0<D →
      (∀ i, 0<q i) → (∀ i, a ≤ (q i)^2) → (∀ i,c*(q i)^2 ≤ D) →
      let V := diagonal q * rows U J
      a * (D • (1 : Matrix J J ℝ) + w • (V*Vᵀ))⁻¹.trace ≤
        (principal (orientation v O)⁻¹ J)⁻¹.trace := by
  classical
  obtain ⟨O,hO,hcol,cap⟩ := orient_inverse_with_frame v hv U hU hc hstrong hweak
  refine ⟨O,hO,hcol,?_⟩
  intro J q a D ha hD hq hlo hhi
  let A := principal (orientation v O)⁻¹ J
  let R := rows U J
  let S := diagonal q
  let V := S*R
  let F := D • (1 : Matrix J J ℝ) + w • (V*Vᵀ)
  have hA : A.PosDef := (orientation_posDef v hv O hO).inv.submatrix Subtype.val_injective
  have hS : S.conjTranspose=S := by simp [S]
  have hSt : Sᵀ=S := by simp [S]
  have hSA : (S*A*S).PosDef := by
    have h := hA.conjTranspose_mul_mul_same (B:=S) (by
      intro x y h
      funext j
      have hj := congrFun h j
      simpa [S,Matrix.mulVec,dotProduct,diagonal_apply,ite_mul,(hq j).ne'] using hj)
    rwa [hS] at h
  have hG : (V*Vᵀ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose V
  have hF : F.PosDef := (Matrix.PosDef.one.smul hD).add_posSemidef (hG.smul hw)
  have pr : (c • (1 : Matrix J J ℝ) + w • (R*Rᵀ) - A).PosSemidef := by
    convert cap.submatrix (Subtype.val : J → Fin (s+k)) using 1
    ext i j
    simp [A,principal,R,rows,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.one_apply,
      Subtype.coe_inj,Matrix.transpose_apply]
  have localCap := pr.mul_mul_conjTranspose_same S
  rw [hS] at localCap
  have diagGap : (D • (1 : Matrix J J ℝ)-c • (S*S)).PosSemidef := by
    have h := posSemidef_diagonal_iff.mpr (fun j => sub_nonneg.mpr (hhi j))
    convert h using 1
    rw [show S=diagonal q from rfl,diagonal_mul_diagonal]
    ext i j
    by_cases eq : i=j <;> simp [eq,diagonal_apply,Matrix.one_apply,pow_two]
  have gramEq : S*(R*Rᵀ)*S = V*Vᵀ := by simp only [V,transpose_mul,hSt,Matrix.mul_assoc]
  have H := diagGap.add localCap
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,gramEq] at H
  have gap : (F-S*A*S).PosSemidef := by
    convert H using 1
    dsimp only [F]
    abel
  have traceBound := (inverse_difference_psd hSA hF gap).trace_nonneg
  rw [trace_sub] at traceBound
  exact (mul_le_mul_of_nonneg_left (sub_nonneg.mp traceBound) ha).trans
    (scaled_inverse_trace A hA q (fun i => (hq i).ne') a hlo)

#print axioms inverse_scaled_selection
end VolumePaper.MultiEnd
