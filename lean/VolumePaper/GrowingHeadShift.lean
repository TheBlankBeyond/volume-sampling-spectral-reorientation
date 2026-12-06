import VolumePaper.GrowingHeadScoreSums

namespace VolumePaper.ExpansionSpectralMean
open Matrix Finset VolumePaper.Model
noncomputable section

/-- The residual in the upper-resolvent shift is a congruence of the
earlier positive inverse. This does not require the row covariance to
commute with either barrier. -/
theorem upper_shift_error {d : ℕ} (C : Square d) (hC : C.PosDef) {δ : ℝ} (hδ : 0≤δ) :
    let D := C+δ • (1 : Square d)
    (C⁻¹-D⁻¹-δ • (D⁻¹*D⁻¹)).PosSemidef := by
  let D := C+δ • (1 : Square d)
  have hD : D.PosDef := hC.add_posSemidef (Matrix.PosDef.one.posSemidef.smul hδ)
  have cU : IsUnit C.det := isUnit_iff_ne_zero.mpr hC.det_pos.ne'
  have dU : IsUnit D.det := isUnit_iff_ne_zero.mpr hD.det_pos.ne'
  have diff : D-C=δ • (1 : Square d) := add_sub_cancel_left _ _
  have dsub : C⁻¹-D⁻¹=δ • (C⁻¹*D⁻¹) := calc
    _ = C⁻¹*(D-C)*D⁻¹ := by
      rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc C⁻¹ D,
        mul_nonsing_inv _ dU,Matrix.mul_one,nonsing_inv_mul _ cU,Matrix.one_mul]
    _ = _ := by rw [diff,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  have dsub' : C⁻¹-D⁻¹=δ • (D⁻¹*C⁻¹) := calc
    _ = D⁻¹*(D-C)*C⁻¹ := by
      rw [Matrix.mul_sub,Matrix.sub_mul,nonsing_inv_mul _ dU,Matrix.one_mul,
        Matrix.mul_assoc D⁻¹ C,mul_nonsing_inv _ cU,Matrix.mul_one]
    _ = _ := by rw [diff,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  have eq : C⁻¹-D⁻¹-δ • (D⁻¹*D⁻¹) = (δ*δ) • (D⁻¹*C⁻¹*D⁻¹) := calc
    _ = δ • ((C⁻¹-D⁻¹)*D⁻¹) := by rw [Matrix.sub_mul,smul_sub,←dsub]
    _ = _ := by rw [dsub',Matrix.smul_mul,smul_smul]
  change (C⁻¹-D⁻¹-δ • (D⁻¹*D⁻¹)).PosSemidef
  rw [eq]
  have sym : (D⁻¹)ᴴ=D⁻¹ := hD.inv.isHermitian.eq
  have p := hC.inv.posSemidef.mul_mul_conjTranspose_same (B := D⁻¹)
  rw [sym] at p
  exact p.smul (mul_nonneg hδ hδ)

theorem covariance_trace_nonneg {d n : ℕ} (v : RMat n d) (Q : Square d)
    (hQ : Q.PosSemidef) : 0≤(Q*(∑ i,vecMulVec (v i) (v i))).trace := by
  rw [←quadratic_score_trace]
  exact sum_nonneg (fun i _ => by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg (v i))

theorem upper_shift_weighted_trace {d n : ℕ} (v : RMat n d) (P C : Square d)
    (cov : ∑ i,vecMulVec (v i) (v i)=P) (hC : C.PosDef) {δ : ℝ} (hδ : 0≤δ) :
    let D := C+δ • (1 : Square d)
    δ*(D⁻¹*D⁻¹*P).trace≤(C⁻¹*P).trace-(D⁻¹*P).trace := by
  let D := C+δ • (1 : Square d)
  have z := covariance_trace_nonneg v (C⁻¹-D⁻¹-δ • (D⁻¹*D⁻¹)) (upper_shift_error C hC hδ)
  rw [cov,Matrix.sub_mul,Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_sub,trace_smul,smul_eq_mul] at z
  exact sub_nonneg.mp z

#print axioms upper_shift_weighted_trace

end
end VolumePaper.ExpansionSpectralMean
