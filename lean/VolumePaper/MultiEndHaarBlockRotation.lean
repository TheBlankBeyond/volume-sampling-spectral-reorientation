import VolumePaper.MultiEndHaarRectangularDual
import VolumePaper.MatchedOrbit

namespace VolumePaper.MultiEnd
open Matrix MeasureTheory VolumePaper.Model
open scoped BigOperators

/-- Right invariance of prescribed columns of an actual Haar orthogonal
matrix. This can be used separately at each fixed observation pattern. -/
theorem haar_frame_right_rotation {N q : ℕ} (e : Fin q ↪ Fin N) (O : RealOrthogonal q) :
    MeasurePreserving (fun U : RMat N q=>U*O.val) (haarFrame N q e) (haarFrame N q e) := by
  let C := (1 : Square N).submatrix id e
  have pc : Parseval C := compressed_orthogonal_parseval e 1 (by simp [Orthogonal,Parseval])
  have po : Parseval (C*O.val) := by
    change (C*O.val)ᵀ*(C*O.val)=1
    rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Cᵀ C,show Cᵀ*C=1 from pc,Matrix.one_mul]
    exact O.property.1
  have law := haar_frame_of_parseval e (C*O.val) po
  have pick (A : Square N) : A*C=A.submatrix id e := by
    ext i j
    simp [C,Matrix.mul_apply,Matrix.submatrix_apply,Matrix.one_apply,mul_ite]
  have meas : Measurable (fun U : RMat N q=>U*O.val) := by
    apply measurable_pi_iff.mpr; intro i; apply measurable_pi_iff.mpr; intro j
    change Measurable (fun U : Fin N→Fin q→ℝ=>∑k,U i k*O.val k j)
    fun_prop
  refine ⟨meas,?_⟩
  unfold haarFrame
  rw [Measure.map_map meas (measurable_frame_columns e)]
  convert law.map_eq using 2
  funext A
  exact (congrArg (fun B=>B*O.val) (pick A.val).symm).trans (Matrix.mul_assoc _ _ _)

/-- For fixed physical row labels, the transposed block has a rotationally
invariant distribution in its observation coordinates. -/
theorem haar_block_right_rotation {N r q : ℕ} (e : Fin r ↪ Fin N) (f : Fin q ↪ Fin N)
    (O : RealOrthogonal q) :
    let μ := (haarFrame N r e).map (fun U=>(U.submatrix f id)ᵀ)
    MeasurePreserving (fun X : RMat r q=>X*O.val) μ μ := by
  rw [transposed_haar_block e f]
  let S (U : RMat N q) := U.submatrix e id
  have ms : Measurable S := by
    apply measurable_pi_iff.mpr; intro i; apply measurable_pi_iff.mpr; intro j
    change Measurable (fun U : Fin N→Fin q→ℝ=>U (e i) j)
    fun_prop
  have mw : Measurable (fun X : RMat r q=>X*O.val) := by
    apply measurable_pi_iff.mpr; intro i; apply measurable_pi_iff.mpr; intro j
    change Measurable (fun U : Fin r→Fin q→ℝ=>∑k,U i k*O.val k j)
    fun_prop
  have inv := haar_frame_right_rotation f O
  refine ⟨mw,?_⟩
  change ((haarFrame N q f).map S).map _=(haarFrame N q f).map S
  rw [Measure.map_map mw ms]
  calc _ = (haarFrame N q f).map (S ∘ fun U=>U*O.val) := rfl
       _ = ((haarFrame N q f).map (fun U=>U*O.val)).map S := (Measure.map_map ms inv.measurable).symm
       _ = _ := by rw [inv.map_eq]

#print axioms haar_block_right_rotation
end VolumePaper.MultiEnd
