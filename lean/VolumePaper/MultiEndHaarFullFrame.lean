import VolumePaper.MultiEndHaarPolarOrbit
import VolumePaper.MultiEndOrder

namespace VolumePaper.MultiEnd
open Matrix Finset MeasureTheory VolumePaper.Model
open scoped BigOperators

theorem haar_frame_parseval {N r : ℕ} (e : Fin r ↪ Fin N) :
    ∀ᵐ U ∂haarFrame N r e, Parseval U := by
  let F (Q : RealOrthogonal N) := Q.val.submatrix id e
  letI : BorelSpace (Square r) := inferInstanceAs (BorelSpace (Fin r→Fin r→ℝ))
  letI : MeasurableSingletonClass (Square r) := inferInstanceAs (MeasurableSingletonClass (Fin r→Fin r→ℝ))
  have ms : MeasurableSet {U : RMat N r | Parseval U} := by
    let G (U : Fin N→Fin r→ℝ) := (Matrix.of U)ᵀ*(Matrix.of U)
    have cm : Continuous G := by
      apply continuous_pi; intro i; apply continuous_pi; intro j
      change Continuous (fun U : Fin N→Fin r→ℝ=>∑k,U k i*U k j)
      fun_prop
    exact cm.measurable (measurableSet_singleton (1 : Square r))
  change ∀ᵐ U ∂(orthogonalHaar N).map F,Parseval U
  apply (ae_map_iff (measurable_frame_columns e).aemeasurable ms).mpr
  apply Filter.Eventually.of_forall; intro Q
  have ort : Q.valᵀ*Q.val=1 := Q.property.1
  change (F Q)ᵀ*(F Q)=1
  ext i j
  change (Q.valᵀ*Q.val) (e i) (e j)=(1 : Square r) i j
  rw [ort]
  simp [Matrix.one_apply,e.injective.eq_iff]

theorem haar_zero_ridge_monotone {N r q : ℕ} (f : Fin q ↪ Fin N) (U : RMat N r)
    {c z u : ℝ} (cp : 0<c) (zn : 0≤z) (inc : z≤u) (pd : ((U.submatrix f id)*(U.submatrix f id)ᵀ).PosDef) :
    let B := (U.submatrix f id)*(U.submatrix f id)ᵀ
    (c • B+u • (1 : Square q))⁻¹.trace ≤ (c • B+z • (1 : Square q))⁻¹.trace := by
  let B := (U.submatrix f id)*(U.submatrix f id)ᵀ
  have D (v : ℝ) (vn : 0≤v) : (c • B+v • (1 : Square q)).PosDef :=
    (pd.smul cp).add_posSemidef (Matrix.PosSemidef.one.smul vn)
  have diff : ((c • B+u • (1 : Square q))-(c • B+z • (1 : Square q))).PosSemidef := by
    rw [show c • B+u • (1 : Square q)-(c • B+z • (1 : Square q))=(u-z) • 1 by rw [sub_smul]; abel]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr inc)
  have tr := (inverse_difference_psd (D z zn) (D u (zn.trans inc)) diff).trace_nonneg
  rw [trace_sub] at tr
  exact sub_nonneg.mp tr

#print axioms haar_frame_parseval
#print axioms haar_zero_ridge_monotone
end VolumePaper.MultiEnd
