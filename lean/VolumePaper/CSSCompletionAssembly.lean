import VolumePaper.CSSEndCovariance

namespace VolumePaper.CSSEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- Algebra of the two nested physical interpolation steps. Both
coefficient matrices use the same distinct set of labels I. -/
theorem compose_css_estimators {n d q : ℕ} (U : RMat n d) (V : RMat n 2)
    (Z : RMat n q) (I : Finset (Fin n))
    (A : Matrix (Fin d) I ℝ) (B : Matrix (Fin 2) I ℝ)
    (hU : Parseval U) (hV : Parseval V) (hVU : Vᵀ*U=0)
    (hUZ : Uᵀ*Z=0) (hVZ : Vᵀ*Z=0)
    (hA : A*((inclusion I)ᵀ*U)=1) (hAV : A*((inclusion I)ᵀ*V)=0)
    (hB : B*((inclusion I)ᵀ*V)=1) :
    let R := (inclusion I)ᵀ
    let D := A*(R*Z)
    let E := B*(R*(Z-U*D))
    ∃ C : Matrix (Fin n) I ℝ, C*(R*U)=U ∧ C*(R*V)=V ∧
      ((Z-C*(R*Z))ᵀ*(Z-C*(R*Z))).trace =
        (Zᵀ*Z).trace+(Dᵀ*D).trace+(Eᵀ*E).trace := by
  let R := (inclusion I)ᵀ
  let D := A*(R*Z)
  let Z' := Z-U*D
  let E := B*(R*Z')
  let C : Matrix (Fin n) I ℝ := U*A + V*(B-B*(R*U)*A)
  refine ⟨C,?_,?_,?_⟩
  · change C*(R*U)=U
    simp only [C,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_assoc,
      show A*(R*U)=1 from hA, Matrix.mul_one,sub_self,Matrix.mul_zero,add_zero]
  · change C*(R*V)=V
    simp only [C,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_assoc,
      show A*(R*V)=0 from hAV,show B*(R*V)=1 from hB,Matrix.mul_one,Matrix.mul_zero,
      sub_zero,zero_add]
  · have e : B*(R*Z)-(B*(R*U)*A)*(R*Z)=E := by
      simp only [E,Z',D,Matrix.mul_sub,Matrix.mul_assoc]
    have f : Z-C*(R*Z)=Z'-V*E := by
      dsimp only [C,Z',D]
      rw [Matrix.add_mul,Matrix.mul_assoc U A,Matrix.mul_assoc V,Matrix.sub_mul,e]
      abel
    rw [f,residual_tail_trace V Z' E hV (residual_tail_orthogonal U V Z D hVU hVZ)]
    change ((Z-U*D)ᵀ*(Z-U*D)).trace+(Eᵀ*E).trace=_
    rw [residual_tail_trace U Z D hU hUZ]

#print axioms compose_css_estimators
end VolumePaper.CSSEnd
