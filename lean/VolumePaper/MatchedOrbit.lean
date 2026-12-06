import VolumePaper.FrameExtension
import VolumePaper.MeanLimit
import Mathlib.Tactic.Linarith

namespace VolumePaper.Model

open Matrix Finset

/-- Positions of the inverse eigenvalues equal to `1+t`. -/
def matchedPositions {n d : ℕ} (e : Fin d ↪ Fin n) : Finset (Fin n) :=
  Finset.univ.map e

noncomputable def matchedSpectrum {n d : ℕ} (e : Fin d ↪ Fin n) (t : ℝ) (i : Fin n) : ℝ :=
  (t + if i ∈ matchedPositions e then 1 else 0)⁻¹

noncomputable def ridgeCost {n d : ℕ} (U : RMat n d) (J : Finset (Fin n)) (t : ℝ) : ℝ :=
  (t • (1 : Matrix J J ℝ) + gram U J)⁻¹.trace

noncomputable def ridgeMinimum {n d : ℕ} (U : RMat n d) (t : ℝ) : ℝ :=
  sInf {r | ∃ J : Finset (Fin n), J.card = d ∧ r = ridgeCost U J t}

noncomputable def ridgeMaximum (n d : ℕ) (t : ℝ) : ℝ :=
  sSup {r | ∃ U : RMat n d, Parseval U ∧ r = ridgeMinimum U t}

theorem compressed_orthogonal_parseval {n d : ℕ} (e : Fin d ↪ Fin n)
    (O : Square n) (hO : Orthogonal O) : Parseval (O.submatrix id e) := by
  unfold Parseval
  ext i j
  have H := congrArg (fun A : Square n => A (e i) (e j)) hO
  simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using H

/-- Complementary block residual on the matched positive ray. -/
theorem matched_residual {n d : ℕ} (e : Fin d ↪ Fin n) (O : Square n)
    (hO : Orthogonal O) {t : ℝ} (ht : 0 < t) (I : Finset (Fin n)) :
    residual (orientation (matchedSpectrum e t) O) I =
      ridgeCost (O.submatrix id e) Iᶜ t := by
  classical
  have ht' (i : Fin n) : t + (if i ∈ matchedPositions e then (1 : ℝ) else 0) ≠ 0 := by
    split <;> linarith
  have h (i : Fin n) : matchedSpectrum e t i ≠ 0 := inv_ne_zero (ht' i)
  have hO₂ : O * O.transpose = 1 := mul_eq_one_comm.mp hO
  unfold residual ridgeCost
  rw [inverse_orientation O hO _ h]
  have diag_eq :
      Matrix.diagonal (fun i => (matchedSpectrum e t i)⁻¹) =
        t • (1 : Square n) + Matrix.diagonal (fun i => if i ∈ matchedPositions e then 1 else 0) := by
    ext i j
    by_cases H : i = j
    · subst j
      simp [matchedSpectrum]
    · simp [H, matchedSpectrum, Matrix.one_apply]
  unfold orientation
  rw [diag_eq, Matrix.mul_add, Matrix.add_mul]
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hO₂]
  congr 2
  ext i j
  simp only [principal, Matrix.add_apply, Matrix.submatrix_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, gram, rows, id_eq, Subtype.coe_inj]
  congr 1
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, transpose_apply, Matrix.submatrix_apply, id_eq]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, ← Finset.sum_filter]
  change _ = ∑ a : Fin d, _
  have hh : Finset.univ.filter (fun i => i ∈ matchedPositions e) = matchedPositions e := by
    ext a
    simp
  rw [hh, matchedPositions, Finset.sum_map]

/-- On the prescribed matched ray the protected numerator uses precisely
the possible real Parseval frames and all physical omitted subsets. -/
theorem matched_numerator {n d k : ℕ} (e : Fin d ↪ Fin n) (hk : k + d = n)
    {t : ℝ} (ht : 0 < t) : x (matchedSpectrum e t) k = ridgeMaximum n d t := by
  classical
  unfold x ridgeMaximum
  congr 1
  apply Set.ext
  intro r
  have H (O : Square n) (hO : Orthogonal O) :
    sInf {v | ∃ I : Finset (Fin n), I.card = k ∧
      v = residual (orientation (matchedSpectrum e t) O) I} =
      ridgeMinimum (O.submatrix id e) t := by
    unfold ridgeMinimum
    congr 1
    apply Set.ext
    intro v
    constructor
    · rintro ⟨I,hI,rfl⟩
      exact ⟨Iᶜ, by rw [card_compl, Fintype.card_fin, hI]; omega,
        matched_residual e O hO ht I⟩
    · rintro ⟨J,hJ,rfl⟩
      refine ⟨Jᶜ, by rw [card_compl, Fintype.card_fin, hJ]; omega, ?_⟩
      rw [matched_residual e O hO ht, compl_compl]
  constructor
  · rintro ⟨O,hO,hr⟩
    exact ⟨_, compressed_orthogonal_parseval e O hO, hr.trans (H O hO)⟩
  · rintro ⟨U,hU,hr⟩
    obtain ⟨O,hO,hOU⟩ := extend_parseval e U hU
    have HU : O.submatrix id e = U := by ext i j; exact hOU i j
    exact ⟨O,hO,hr.trans (by rw [H O hO, HU])⟩

end VolumePaper.Model
