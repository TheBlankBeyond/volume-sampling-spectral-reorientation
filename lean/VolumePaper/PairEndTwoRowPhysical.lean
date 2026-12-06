import VolumePaper.PairEndTwoRowPolynomial
import VolumePaper.PairEndPairCost

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

theorem pair_principal_oriented_moment {n : ℕ} (w : Fin n→ℝ) (O : Square n)
    {i j : Fin n} (ne : i≠j) :
    (principal (orientation w O) {i,j}).submatrix (PairSharp.pairEquiv i j ne)
      (PairSharp.pairEquiv i j ne)=twoRowMoment (O i) (O j) w := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [principal,twoRowMoment,PairSharp.pairEquiv,pairtail_orient_entry] <;>
    (apply sum_congr rfl; intro q _; ring)

theorem oriented_square_pair {n : ℕ} (w : Fin n→ℝ) (O : Square n) (ho : Orthogonal O) :
    orientation w O*orientation w O=orientation (fun i => (w i)^2) O := by
  have H : Oᵀ*O=1 := ho
  have Q : diagonal w*diagonal w=diagonal (fun i => (w i)^2) := by
    rw [diagonal_mul_diagonal]
    simp [pow_two]
  unfold orientation
  calc
    _ = O*diagonal w*(Oᵀ*O)*diagonal w*Oᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [H,Matrix.mul_one,Matrix.mul_assoc O, Q]

/-- Exact selected-pair residual as a polynomial quotient on the original
orthogonal orbit. The duplicated orders have the same common factor. -/
theorem physical_pair_weighted_residual {n : ℕ} (w : Fin n→ℝ) (wp : ∀i,0<w i)
    (O : Square n) (ho : Orthogonal O) {i j : Fin n} (ne : i≠j) :
    let T := ∑q,w q
    let f := fun a b => w a*w b*pairWeight (O i) (O j) a b
    residual (orientation w O) {i,j} =
      (∑a,∑b,f a b*(T-w a-w b))/(∑a,∑b,f a b) := by
  let I : Finset (Fin n) := {i,j}
  let K := orientation w O
  let e := PairSharp.pairEquiv i j ne
  let P := principal K I
  let L := principal (K*K) I
  have kh : K.PosDef := orientation_posDef w wp O ho
  have ph : P.PosDef := kh.submatrix Subtype.val_injective
  have dp : (twoRowMoment (O i) (O j) w).det≠0 := by
    have H := congrArg Matrix.det (pair_principal_oriented_moment w O ne)
    rw [det_submatrix_equiv_self] at H
    exact H ▸ ph.det_pos.ne'
  have Kt : K.trace=∑i,w i := by
    change (O*diagonal w*Oᵀ).trace=_
    rw [trace_mul_cycle,show Oᵀ*O=1 from ho,Matrix.one_mul,trace_diagonal]
  have hP : P.submatrix e e=twoRowMoment (O i) (O j) w :=
    pair_principal_oriented_moment w O ne
  have hL : L.submatrix e e=twoRowMoment (O i) (O j) (fun i => (w i)^2) := by
    change (principal (K*K) I).submatrix e e=_
    rw [show K*K=orientation (fun i => (w i)^2) O from oriented_square_pair w O ho]
    exact pair_principal_oriented_moment _ O ne
  have res : residual K I=K.trace-(P⁻¹*L).trace := physical_covariance_moments K kh I
  have tr : (P⁻¹*L).trace=((P.submatrix e e)⁻¹*L.submatrix e e).trace := by
    rw [inv_submatrix_equiv,submatrix_mul_equiv]
    exact (e.sum_comp (fun k => (P⁻¹*L) k k)).symm
  dsimp only
  change residual K I=_
  rw [res,Kt,tr,hP,hL]
  exact two_row_residual_polynomial (O i) (O j) w _ dp

#print axioms physical_pair_weighted_residual
end
end VolumePaper.PairEnd
