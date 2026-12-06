import VolumePaper.MultiEndDirectRowPairing
import VolumePaper.DesignBasis

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model VolumePaper.Design
open scoped BigOperators

/-- Undo the dimension normalization of the Haar row Gram in the
deterministic physical estimator. -/
theorem direct_estimator_pairing_scale {N r q : ℕ} (np : 0<N) (G : RMat r q) (w : Fin q→ℝ)
    {u : ℝ} (up : 0<u) :
    (∑i,w i*(Gᵀ*G+(u/N) • (1 : Square q))⁻¹ i i)=(N:ℝ)*weightedGram w (directRowResolvent N u G) := by
  have nr : 0<(N:ℝ) := by exact_mod_cast np
  let F := (N:ℝ) • (Gᵀ*G)+u • (1 : Square q)
  have fp : F.PosDef := by
    dsimp only [F]; rw [add_comm]
    exact (Matrix.PosDef.one.smul up).add_posSemidef ((posSemidef_conjTranspose_mul_self G).smul nr.le)
  have eq : Gᵀ*G+(u/N) • (1 : Square q)=(N:ℝ)⁻¹ • F := by
    simp [F,smul_add,smul_smul,nr.ne',div_eq_inv_mul]
  rw [eq,inv_smul_real F (inv_ne_zero nr.ne') fp.det_pos.ne',inv_inv]
  change (∑i,w i*((N:ℝ)*F⁻¹ i i))=(N:ℝ)*∑i,w i*F⁻¹ i i
  rw [mul_sum]; exact sum_congr rfl (fun i _=>by ring)

theorem weighted_pullback_trace {q b : ℕ} (w : Fin b→ℝ) (V : RMat q b) (A : Square q) :
    weightedGram w (Vᵀ*A*V)=(V*diagonal w*Vᵀ*A).trace := by
  have eq : weightedGram w (Vᵀ*A*V)=(diagonal w*(Vᵀ*A*V)).trace := by simp [weightedGram,trace,Matrix.diagonal_mul]
  rw [eq,←Matrix.mul_assoc (diagonal w),Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Pair the bridge noise using its original eigenvalues even when the
estimator diagonalizes its restriction on the selected physical rows. -/
theorem direct_bridge_estimator_pairing {N r b q : ℕ} (np : 0<N) (R : RMat q r) (C : RMat q b)
    (Z : RealOrthogonal b) (w : Fin b→ℝ) (O : RealOrthogonal q) (t : Fin q→ℝ)
    (spec : O.val*diagonal t*O.valᵀ=(C*Z.val)*diagonal w*(C*Z.val)ᵀ) {u : ℝ} (up : 0<u) :
    let G := Rᵀ*O.val
    let A := ((N:ℝ) • (R*Rᵀ)+u • (1 : Square q))⁻¹
    (∑i,t i*(Gᵀ*G+(u/N) • (1 : Square q))⁻¹ i i)=(N:ℝ)*weightedGram w (Z.valᵀ*(Cᵀ*A*C)*Z.val) := by
  let A := directRowResolvent N u Rᵀ
  change (∑i,t i*((Rᵀ*O.val)ᵀ*(Rᵀ*O.val)+(u/N) • (1 : Square q))⁻¹ i i)=_
  rw [direct_estimator_pairing_scale np _ _ up,direct_resolvent_conjugation]
  have h := weighted_pullback_trace t O.val A
  rw [spec,←weighted_pullback_trace] at h
  have eq : A=((N:ℝ) • (R*Rᵀ)+u • (1 : Square q))⁻¹ := by simp [A,directRowResolvent]
  rw [←eq]
  exact congrArg (fun x=>(N:ℝ)*x) (by simpa only [transpose_mul,Matrix.mul_assoc] using h)

#print axioms direct_estimator_pairing_scale
#print axioms direct_bridge_estimator_pairing
end VolumePaper.MultiEnd
