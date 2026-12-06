import VolumePaper.MultiEndOrthogonalHaar
import VolumePaper.FrameExtension
import Mathlib.Analysis.Matrix.Order

namespace VolumePaper.MultiEnd
open Matrix MeasureTheory VolumePaper.Model
open scoped BigOperators MatrixOrder

/-- Orbit of the fixed-rank projection under a normalized real Haar
orthogonal matrix. Any fixed Parseval representative has the same law. -/
noncomputable def haarFrame (N r : ℕ) (e : Fin r ↪ Fin N) : Measure (RMat N r) :=
  (orthogonalHaar N).map (fun Q : RealOrthogonal N=>(Q.val).submatrix id e)

theorem measurable_frame_columns {N r : ℕ} (e : Fin r ↪ Fin N) :
    Measurable (fun Q : RealOrthogonal N=>Q.val.submatrix id e) := by
  apply measurable_pi_iff.mpr; intro i
  apply measurable_pi_iff.mpr; intro j
  have pick : Measurable (fun A : Fin N→Fin N→ℝ=>A i (e j)) := by fun_prop
  exact pick.comp measurable_subtype_coe

instance haar_frame_probability (N r : ℕ) (e : Fin r ↪ Fin N) : IsProbabilityMeasure (haarFrame N r e) :=
  Measure.isProbabilityMeasure_map (measurable_frame_columns e).aemeasurable

theorem haar_frame_of_parseval {N r : ℕ} (e : Fin r ↪ Fin N) (U : RMat N r) (pu : Parseval U) :
    MeasurePreserving (fun Q : RealOrthogonal N=>Q.val*U) (orthogonalHaar N) (haarFrame N r e) := by
  obtain ⟨O,ho,columns⟩ := extend_parseval e U pu
  let W : RealOrthogonal N := ⟨O,ho,mul_eq_one_comm.mp ho⟩
  let select (Q : RealOrthogonal N) := Q.val.submatrix id e
  have ms : Measurable select := measurable_frame_columns e
  have first : MeasurePreserving select (orthogonalHaar N) (haarFrame N r e) := ⟨ms,rfl⟩
  have law := first.comp (measurePreserving_mul_right (orthogonalHaar N) W)
  have identity : (select ∘ (fun Q : RealOrthogonal N=>Q*W))=(fun Q : RealOrthogonal N=>Q.val*U) := by
    funext Q i j
    change (∑a,Q.val i a*O a (e j))=∑a,Q.val i a*U a j
    simp only [columns]
  rw [identity] at law
  exact law

/-- Congruence orbit of an actual rectangular sample. The existence
statement is pointwise; later Haar averaging does not require a measurable
choice of eigenvectors or of the orthogonal completion. -/
theorem rectangular_polar_gram {N r : ℕ} (A : RMat N r) (pos : (Aᵀ*A).PosDef) :
    ∃U : RMat N r, Parseval U ∧ A*Aᵀ=U*(Aᵀ*A)*Uᵀ := by
  let G := Aᵀ*A
  let S := CFC.sqrt G
  have realS : Sᵀ=S := (CFC.sqrt_nonneg G).posSemidef.isHermitian
  have square : S*S=G := CFC.sqrt_mul_sqrt_self G pos.posSemidef.nonneg
  have unit : IsUnit S.det := by
    rw [isUnit_iff_ne_zero]
    intro zero
    have det := congrArg Matrix.det square
    rw [Matrix.det_mul,zero,zero_mul] at det
    exact pos.det_pos.ne' det.symm
  have si : S⁻¹*S=1 := Matrix.nonsing_inv_mul _ unit
  have is : S*S⁻¹=1 := Matrix.mul_nonsing_inv _ unit
  let U := A*S⁻¹
  have tr : (S⁻¹)ᵀ=S⁻¹ := by rw [Matrix.transpose_nonsing_inv,realS]
  refine ⟨U,?_,?_⟩
  · change (A*S⁻¹)ᵀ*(A*S⁻¹)=1
    rw [transpose_mul,tr,←Matrix.mul_assoc _ A,Matrix.mul_assoc S⁻¹ Aᵀ A]
    change (S⁻¹*G)*S⁻¹=1
    rw [←square,←Matrix.mul_assoc,si,one_mul,is]
  · have recover : U*S=A := by
      change A*S⁻¹*S=A
      rw [Matrix.mul_assoc,si,Matrix.mul_one]
    change A*Aᵀ=U*G*Uᵀ
    rw [←square,←Matrix.mul_assoc,recover,Matrix.mul_assoc,←realS,←transpose_mul,recover]

#print axioms haar_frame_of_parseval
#print axioms rectangular_polar_gram
end VolumePaper.MultiEnd
