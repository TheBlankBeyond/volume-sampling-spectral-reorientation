import VolumePaper.CSSEndSharpness
import VolumePaper.SchurResidualFidelity

namespace VolumePaper.CSSEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- The Schur residual is the squared Frobenius loss of the orthogonal
projection onto the selected column span. This version applies whenever
the full Gram is positive definite, including the sharpness witnesses. -/
theorem positive_gram_projection {m n : ℕ} (X : RMat m n)
    (hk : (Xᵀ*X).PosDef) (I : Finset (Fin n)) :
    let Y := X.submatrix id (Subtype.val : I → Fin n)
    let P := Y*(Yᵀ*Y)⁻¹*Yᵀ
    Pᵀ=P ∧ P*P=P ∧ P*Y=Y ∧
      ((X-P*X)ᵀ*(X-P*X)).trace = residual (Xᵀ*X) I := by
  classical
  let K := Xᵀ*X
  let S := inclusion I
  let Y := X.submatrix id (Subtype.val : I → Fin n)
  have yS : Y=X*S := by
    change _ = X*(1:Square n).submatrix (Equiv.refl _) Subtype.val
    rw [mul_submatrix_one]
    rfl
  have left {c : Type} (A : Matrix (Fin n) c ℝ) : Sᵀ*A=A.submatrix Subtype.val id := by
    have hS : Sᵀ=(1:Square n).submatrix Subtype.val id := by
      simp [S,inclusion,transpose_submatrix]
    rw [hS]
    change (1:Square n).submatrix Subtype.val (Equiv.refl _) * A = _
    rw [one_submatrix_mul]
    rfl
  have right {c : Type} (A : Matrix c (Fin n) ℝ) : A*S=A.submatrix id Subtype.val := by
    change A*(1:Square n).submatrix (Equiv.refl _) Subtype.val=_
    rw [mul_submatrix_one]
    rfl
  let A := Yᵀ*Y
  have hp : A=principal K I := by
    rw [show A=Yᵀ*Y from rfl,yS,transpose_mul,
      show Sᵀ*Xᵀ*(X*S)=Sᵀ*(K*S) by simp [K,Matrix.mul_assoc],left (K*S),right K]
    rfl
  have hA : A.PosDef := hp ▸ hk.submatrix Subtype.val_injective
  have hu : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  let P := Y*A⁻¹*Yᵀ
  have hAT : (A⁻¹)ᵀ=A⁻¹ := hA.inv.isHermitian
  have hP : Pᵀ=P := by
    simp only [P,transpose_mul,transpose_transpose,hAT,Matrix.mul_assoc]
  have hPY : P*Y=Y := by
    change (Y*A⁻¹)*Yᵀ*Y=_
    rw [Matrix.mul_assoc (Y*A⁻¹),←show A=Yᵀ*Y from rfl,Matrix.mul_assoc,
      nonsing_inv_mul A hu,Matrix.mul_one]
  have hPP : P*P=P := by
    nth_rw 2 [show P=Y*A⁻¹*Yᵀ from rfl]
    rw [←Matrix.mul_assoc,←Matrix.mul_assoc,hPY]
  refine ⟨hP,hPP,hPY,?_⟩
  have H : X-P*X=((1:Square m)-P)*X := by rw [Matrix.sub_mul,Matrix.one_mul]
  have idem : ((1:Square m)-P)ᵀ*((1:Square m)-P)=1-P := by
    simp only [transpose_sub,transpose_one,hP,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.one_mul,Matrix.mul_one,hPP,sub_self,sub_zero]
  rw [H,transpose_mul,Matrix.mul_assoc Xᵀ, ← Matrix.mul_assoc ((1:Square m)-P)ᵀ, idem,
    Matrix.sub_mul, Matrix.one_mul,Matrix.mul_sub]
  have out : Xᵀ*(P*X)=K*S*(principal K I)⁻¹*(Sᵀ*K) := by
    simp only [P,yS,transpose_mul,hp,K,Matrix.mul_assoc]
  rw [out,right K,left K]
  exact schur_trace_eq_residual K hk I

#print axioms positive_gram_projection

/-- A genuine symmetric projection onto the selected range improves
every candidate interpolant, including for singular data Grams. -/
theorem physical_projection_improves_interpolant {m n : ℕ} {α : Type*} [Fintype α] (X : RMat m n)
    (Y : Matrix (Fin m) α ℝ) (P : Square m) (C : Matrix α (Fin n) ℝ)
    (hp : Pᵀ=P) (hi : P*P=P) (span : P*Y=Y) :
    ((X-P*X)ᵀ*(X-P*X)).trace ≤ ((X-Y*C)ᵀ*(X-Y*C)).trace := by
  let E := (1-P)*X
  let G := P*X-Y*C
  have hE : E=X-P*X := by simp [E,Matrix.sub_mul]
  have hG : E+G=X-Y*C := by simp only [hE,G]; abel
  have p0 : (1-P)*P=0 := by rw [Matrix.sub_mul,Matrix.one_mul,hi,sub_self]
  have y0 : (1-P)*Y=0 := by rw [Matrix.sub_mul,Matrix.one_mul,span,sub_self]
  have cross : Eᵀ*G=0 := by
    change ((1-P)*X)ᵀ*(P*X-Y*C)=0
    rw [transpose_mul,transpose_sub,transpose_one,hp,Matrix.mul_assoc,Matrix.mul_sub,
      ← Matrix.mul_assoc (1-P) P X,← Matrix.mul_assoc (1-P) Y C,p0,y0,
      Matrix.zero_mul,Matrix.zero_mul,sub_self,Matrix.mul_zero]
  have cross' : Gᵀ*E=0 := by
    simpa only [transpose_mul,transpose_transpose,transpose_zero] using congrArg Matrix.transpose cross
  rw [←hE,←hG,transpose_add,Matrix.mul_add,Matrix.add_mul,Matrix.add_mul,cross,cross',
    add_zero,zero_add,trace_add]
  exact le_add_of_nonneg_right (by
    simpa only [conjTranspose,star_trivial] using (posSemidef_conjTranspose_mul_self G).trace_nonneg)

#print axioms physical_projection_improves_interpolant
end VolumePaper.CSSEnd
