import VolumePaper.FixedEndInverseBinCounts

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators Classical
noncomputable section

private theorem attenuated_gram {k r : ℕ} (X : RMat k r) (a : Fin k → ℝ) :
    let Y : RMat k r := fun i j => a i*X i j
    Yᵀ*Y=Xᵀ*diagonal (fun i => (a i)^2)*X := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.transpose_apply,Matrix.mul_diagonal]
  apply sum_congr rfl
  intro l _
  ring

/-- Distinct-row thinning loses at most the common factor c in the direct
ridge game. The diagonal row attenuation is arbitrary in [0,1]. -/
theorem direct_thinned_word {k r : ℕ} (D : Square r) (pd : D.PosDef) (X : RMat k r)
    (a : Fin k → ℝ) (ha : ∀ i,0≤a i ∧ a i≤1) (c : ℝ) (hc : 0<c) (h1 : c≤1) :
    let Y : RMat k r := fun i j => Real.sqrt c⁻¹*a i*X i j
    c*(D+Xᵀ*X)⁻¹.trace≤(D+Yᵀ*Y)⁻¹.trace := by
  let g (i : Fin k) := (Real.sqrt c⁻¹*a i)^2
  have gg i : 0≤g i := sq_nonneg _
  have cmp i : c*g i≤1 := by
    simp only [g,mul_pow,Real.sq_sqrt (inv_nonneg.mpr hc.le),←mul_assoc,mul_inv_cancel₀ hc.ne',one_mul]
    simpa using pow_le_pow_left₀ (ha i).1 (ha i).2 2
  have low := signal_trace_scale D pd X g (fun _ => 1) gg c hc h1 cmp
  dsimp only
  rw [attenuated_gram X (fun i => Real.sqrt c⁻¹*a i)]
  simpa only [diagonal_one,Matrix.mul_one,g] using low

/-- The row-space ridge comparison gives the same c loss in the inverse
game, for any relative values of k and r. -/
theorem inverse_thinned_word {k r : ℕ} (s : ℝ) (hs : 0<s) (B : Square r) (X : RMat k r)
    (a : Fin k → ℝ) (ha : ∀ i,0≤a i ∧ a i≤1) (c : ℝ) (hc : 0<c) (h1 : c≤1) :
    c*inverseRidge s B X≤ inverseRidge s B (fun i j => Real.sqrt c⁻¹*a i*X i j) := by
  let Z : RMat k r := fun i j => a i*X i j
  have atten : inverseRidge s B X≤ inverseRidge s B Z := by
    have low := inverse_word_attenuation_lower s hs B X id a 1 zero_lt_one le_rfl (fun i => by
      simpa using pow_le_pow_left₀ (ha i).1 (ha i).2 2)
    simpa only [Matrix.submatrix_id_id,sub_self,zero_mul,sub_zero] using low
  apply (mul_le_mul_of_nonneg_left atten hc.le).trans
  let R := s • (1 : Square k)
  let G := (Z*B)*(Z*B)ᵀ
  let P := R+G
  let Q := R+c⁻¹ • G
  have rp : R.PosDef := Matrix.PosDef.one.smul hs
  have gp : G.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose (Z*B)
  have pp : P.PosDef := rp.add_posSemidef gp
  have qp : Q.PosDef := rp.add_posSemidef (gp.smul (inv_nonneg.mpr hc.le))
  have gap : (P-c • Q).PosSemidef := by
    have eq : P-c • Q=(1-c) • R := by
      simp only [P,Q,smul_add,smul_smul,mul_inv_cancel₀ hc.ne',one_smul,sub_smul]
      abel
    rw [eq]; exact rp.posSemidef.smul (sub_nonneg.mpr h1)
  have comp := PairEnd.trace_inv_antitone P (c • Q) pp (qp.smul hc) gap
  rw [inv_smul_real _ hc.ne' qp.det_pos.ne',trace_smul,smul_eq_mul] at comp
  have eq : (fun i j => Real.sqrt c⁻¹*a i*X i j : RMat k r)=Real.sqrt c⁻¹ • Z := by
    ext i j; exact mul_assoc _ _ _
  unfold inverseRidge
  rw [eq]
  simp only [Matrix.smul_mul,transpose_smul,Matrix.mul_smul,smul_smul,←pow_two,Real.sq_sqrt (inv_nonneg.mpr hc.le)]
  exact (le_inv_mul_iff₀ hc).mp comp

end
end VolumePaper.FixedEnd

