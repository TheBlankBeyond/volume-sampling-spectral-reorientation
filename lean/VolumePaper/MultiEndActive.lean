import VolumePaper.MultiEndCompressed
import VolumePaper.MultiEndSelected

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Physical active part of the inverse comparison. For every Parseval
frame and every group partition of the active coordinates, construct an
orientation with the exact input eigenvalues. Its inverse-trace floor holds
simultaneously for all omission sets with at least gt-l rows. -/
theorem active_inverse_comparison {g h t l k : ℕ} (U : RMat h t) (hp : Parseval U)
    (q : Fin (h*g) → ℕ) (hq : ∀ i,0<q i)
    (e : (Σ i : Fin (h*g), Fin (q i)) ≃ Fin (t*g+k))
    (v : Fin (t*g+k) → ℝ) (hv : ∀ i,0<v i)
    {α w c a D : ℝ} (hα : 0<α) (hw : 0<w) (hc : 0≤c) (ha : 0≤a) (hD : 0<D)
    (hstrong : ∀ j : Fin (t*g), (v (j.castAdd k))⁻¹≤w)
    (hweak : ∀ j : Fin k, (v (j.natAdd (t*g)))⁻¹≤c)
    (hlo : ∀ i,a ≤ α^2*q i) (hhi : ∀ i,c*(α^2*q i)≤D) :
    ∃ O : Square (t*g+k), Orthogonal O ∧ ∀ J : Finset (Fin (t*g+k)),
      g*t ≤ J.card + l →
      min (a/D) (a*(g-l:ℕ)*basisCost U/(w*α^2+D*basisCost U)) ≤
        (principal (orientation v O)⁻¹ J)⁻¹.trace := by
  classical
  let B := copies g U
  let W : RMat (t*g+k) (t*g) := fun i j => B (e.symm i).1 j / Real.sqrt (q (e.symm i).1)
  have hpW : Parseval W := population_lift q hq e B (copies_parseval g U hp)
  obtain ⟨O,hO,_,H⟩ := inverse_scaled_selection v hv W hpW hw.le hc hstrong hweak
  refine ⟨O,hO,?_⟩
  intro J hJ
  let f (i : J) := (e.symm i.val).1
  let scale (i : J) := α*Real.sqrt (q (f i))
  let R := B.submatrix f id
  have pos (i : J) : 0<Real.sqrt (q (f i):ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq _)
  have sp (i : J) : 0<scale i := mul_pos hα (pos i)
  have scaleSq (i : J) : (scale i)^2=α^2*q (f i) := by
    rw [show scale i=α*Real.sqrt (q (f i)) from rfl,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have p := H J scale a D ha hD sp (fun i => (hlo _).trans_eq (scaleSq i).symm)
    (fun i => by rw [scaleSq]; exact hhi _)
  have exactRows : diagonal scale * rows W J = α • R := by
    ext i j
    rw [Matrix.diagonal_mul]
    change (α*Real.sqrt (q (f i))) * (B (f i) j/Real.sqrt (q (f i))) = α*B (f i) j
    field_simp [(pos i).ne']
  dsimp only at p
  rw [exactRows,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul] at p
  have coeff : w*α*α=w*α^2 := by ring
  rw [coeff] at p
  have lower := selected_copies_floor U f (by simpa using hJ) hD (mul_pos hw (sq_pos_of_pos hα))
  change min D⁻¹ (_/(w*α^2+D*basisCost U)) ≤ (D • (1 : Matrix J J ℝ) +
    (w*α^2) • (R*Rᵀ))⁻¹.trace at lower
  have bound := (mul_le_mul_of_nonneg_left lower ha).trans p
  rw [mul_min_of_nonneg _ _ ha] at bound
  simpa only [div_eq_mul_inv,mul_assoc] using bound

#print axioms active_inverse_comparison
end VolumePaper.MultiEnd
