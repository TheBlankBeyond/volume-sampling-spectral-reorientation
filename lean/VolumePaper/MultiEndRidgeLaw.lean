import VolumePaper.CSSPartialDerivative
import VolumePaper.MultiEndRidge

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.Ridge VolumePaper.CSSEnd
open scoped BigOperators

/-- The regularizing shift defines a probability law on actual retained
principal subsets. Its expected unregularized inverse trace is exactly the
full ridge trace; its expected deletion count is the shift times that trace. -/
theorem ridge_deletion_law {s : ℕ} (P : Square s) (hP : P.PosDef) (r : ℝ) (hr : 0≤r) :
    let A := P+r • (1 : Square s)
    ∃ p : Finset (Fin s) → ℝ,(∀J,0≤p J) ∧ (∑J,p J)=1 ∧
      (∑J,p J*(principal P J)⁻¹.trace)=A⁻¹.trace ∧
      (∑J,p J*(Jᶜ.card:ℝ))=r*A⁻¹.trace := by
  classical
  let A := P+r • (1 : Square s)
  let w (J : Finset (Fin s)) := (principal P J).det*r^Jᶜ.card
  let p (J : Finset (Fin s)) := w J/A.det
  have aP : A.PosDef := hP.add_posSemidef (Matrix.PosSemidef.one.smul hr)
  have det : A.det≠0 := aP.det_pos.ne'
  have hJ (J : Finset (Fin s)) : (principal P J).PosDef := hP.submatrix Subtype.val_injective
  have total : (∑J,w J)=A.det := by
    have e := det_pencil P (1:ℝ) r
    simpa [w,A,minor,principal] using e.symm
  have localDer (J : Finset (Fin s)) :
      HasDerivAt (fun t : ℝ => (principal P J+t • (1 : Matrix J J ℝ)).det*r^Jᶜ.card)
        (w J*(principal P J)⁻¹.trace) 0 := by
    have d := (affine_det_derivative_invertible (principal P J) 1 (hJ J).det_pos.ne').mul_const (r^Jᶜ.card)
    convert d using 1 <;> simp [w] <;> ring
  have ex (t : ℝ) : ∑J : Finset (Fin s),(principal P J+t • (1 : Matrix J J ℝ)).det*r^Jᶜ.card =
      (A+t • (1 : Square s)).det := by
    have e := det_pencil (P+t • (1 : Square s)) (1:ℝ) r
    have sub (J : Finset (Fin s)) : principal P J+t • (1 : Matrix J J ℝ)=principal (P+t • 1) J := by
      ext i j; simp [principal,Matrix.one_apply,Matrix.submatrix_apply]
    simp_rw [sub]
    simpa [A,minor,principal,add_right_comm] using e.symm
  have tr : ∑J,w J*(principal P J)⁻¹.trace=A.det*A⁻¹.trace := by
    have left := HasDerivAt.fun_sum (u:=univ) (fun J _=>localDer J)
    rw [funext ex] at left
    have right := affine_det_derivative_invertible A 1 det
    simpa using left.unique right
  have weightedDer (J : Finset (Fin s)) :
      HasDerivAt (fun t : ℝ => (1+t)^J.card*w J) ((J.card:ℝ)*w J) 0 := by
    simpa using ((((hasDerivAt_id (0:ℝ)).const_add 1).pow J.card).mul_const (w J))
  have ex' (t : ℝ) : (∑ J : Finset (Fin s),(1+t)^J.card*w J)=(A+t • P).det := by
    have e := det_pencil P (1+t) r
    simpa only [A,w,principal,minor,add_smul,one_smul,add_right_comm,mul_assoc] using e.symm
  have counted : ∑J : Finset (Fin s),(J.card:ℝ)*w J=A.det*(A⁻¹*P).trace := by
    have a := HasDerivAt.fun_sum (u:=univ) (fun J _=>weightedDer J)
    rw [funext ex'] at a
    exact a.unique (affine_det_derivative_invertible A P det)
  have trace : (A⁻¹*P).trace=(s:ℝ)-r*A⁻¹.trace := by
    rw [show P=A-r • (1 : Square s) by dsimp [A]; abel,
      Matrix.mul_sub,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det),
      Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_smul,smul_eq_mul,trace_one,Fintype.card_fin]
  refine ⟨p,fun J => div_nonneg (mul_nonneg (hJ J).det_pos.le (pow_nonneg hr _)) aP.det_pos.le,?_,?_,?_⟩
  · simp only [p,←sum_div,total,div_self det]
  · simp only [p,div_mul_eq_mul_div,←sum_div,tr]
    field_simp [det] <;> rfl
  · have elem (J : Finset (Fin s)) : p J*(Jᶜ.card:ℝ) =
        ((s:ℝ)*w J-(J.card:ℝ)*w J)/A.det := by
      rw [card_compl,Fintype.card_fin,Nat.cast_sub ((card_le_univ _).trans_eq (Fintype.card_fin _))]
      dsimp [p]; ring
    simp only [elem,←sum_div,sum_sub_distrib,←mul_sum,total,counted,trace]
    apply (div_eq_iff det).mpr
    ring

#print axioms ridge_deletion_law
end VolumePaper.MultiEnd
