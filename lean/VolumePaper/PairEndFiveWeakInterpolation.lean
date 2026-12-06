import VolumePaper.PairEndFiveWeakCore

namespace VolumePaper.PairEnd.FiveWeak
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- The same prescribed weak axis serves every missing group. The
inverse row, interpolation trace and determinant use the real core. -/
theorem prescribed_interpolation (T s d : Fin 3→ℝ) (A z : ℝ)
    (sp : ∀i,0<s i) (sumS : ∑i,s i=1) (mass : A+∑i,T i=1)
    (eqz : ∀i,(∑j,(A+T j)*s j)/s i=z+2*(A+T i)) (var : 0<variance s d) :
    ∃ V : Square 3,Orthogonal V ∧
      ∀l : Fin 3, let X := V.submatrix l.succAbove Fin.castSucc
        let w := fun i => V (l.succAbove i) (Fin.last 2)
        let N := A • vecMulVec w w+diagonal (T ∘ l.succAbove)
        let Q := X⁻¹*N*X⁻¹ᵀ
        X.det≠0 ∧ Q.trace=1+z ∧ Q 1 1=weakDiagonal s T d A l ∧ Q.det=minorValue s T A l := by
  obtain ⟨V,orth,col,axis⟩ := prescribed_axis s d sp sumS var
  refine ⟨V,orth,?_⟩
  intro l
  let G := l.succAbove
  let X := V.submatrix G Fin.castSucc
  let w := fun i => V (G i) (Fin.last 2)
  let N := A • vecMulVec w w+diagonal (T ∘ G)
  let Q := X⁻¹*N*X⁻¹ᵀ
  let v := variance s d
  let r := Real.sqrt v
  let m := mean s d
  let q (i : Fin 3) := Real.sqrt (s i)*(d i-d l)/r
  have rp : 0<r := Real.sqrt_pos.mpr var
  have rs : r^2=v := Real.sq_sqrt var.le
  have ws (i) : w i*w i=s (G i) := by simp only [w,show Fin.last 2=(2:Fin 3) by decide,col,Real.mul_self_sqrt (sp _).le]
  have norm : w ⬝ᵥ w=1-s l := by
    change (∑i,w i*w i)=_
    simp only [ws]
    rw [Fin.sum_univ_succAbove _ l] at sumS
    change _=1 at sumS
    dsimp only [G]
    linarith only [sumS]
  have gram : X*Xᵀ=1-vecMulVec w w := by
    ext i j
    have H := congrArg (fun M : Square 3 => M (G i) (G j))
      (show V*Vᵀ=1 from mul_eq_one_comm.mp orth)
    change (∑a,V (G i) a*V (G j) a)=(1:Square 3) _ _ at H
    rw [Fin.sum_univ_castSucc] at H
    simpa [X,G,w,Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,Matrix.vecMulVec_apply,
      eq_sub_iff_add_eq] using H
  obtain ⟨unit,tr⟩ := rank_one_interpolation_trace X w (T ∘ G) (s l) A (sp l) norm gram
  have trace : Q.trace=1+z := by
    apply tr.trans
    have Z := (div_eq_iff (sp l).ne').mp (eqz l)
    have full : (∑j,(A+T j)*s j)=A+∑j,T j*s j := by
      simp_rw [add_mul,sum_add_distrib,←mul_sum,sumS,mul_one]
    rw [full,Fin.sum_univ_succAbove (fun j => T j*s j) l] at Z
    rw [Fin.sum_univ_succAbove T l] at mass
    simp only [Function.comp_apply,pow_two,ws,G]
    rw [add_div' _ _ _ (sp l).ne',div_eq_iff (sp l).ne']
    nlinarith only [Z,congrArg (fun x : ℝ => x*s l) mass]
  have expand (i : Fin 3) : q i=V i 1+((m-d l)/r)*V i 2 := by
    rw [axis,col];dsimp only [q,m,r,v];ring
  have ql : q l=0 := by simp [q]
  have sums (j : Fin 3) : (∑i,q i*V i j)=(1:Square 3) 1 j+((m-d l)/r)*(1:Square 3) 2 j := by
    simp_rw [expand,add_mul,sum_add_distrib,mul_assoc,←mul_sum]
    change (Vᵀ*V) 1 j+((m-d l)/r)*(Vᵀ*V) 2 j=_
    rw [show Vᵀ*V=1 from orth]
  have rem (j : Fin 3) : (∑i,q (G i)*V (G i) j)=∑i,q i*V i j := by
    rw [Fin.sum_univ_succAbove (fun i => q i*V i j) l,ql,zero_mul,zero_add]
  have interp : (q ∘ G) ᵥ*X=![0,1] := by
    funext i
    change (∑k,q (G k)*V (G k) i.castSucc)=_
    rw [rem,sums]
    fin_cases i <;> norm_num [Matrix.one_apply,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  have row (j : Fin 2) : X⁻¹ 1 j=q (G j) := by
    have h := congrArg (fun p : Fin 2→ℝ => (p ᵥ* X⁻¹) j) interp
    dsimp only at h
    rw [vecMul_vecMul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr unit),vecMul_one] at h
    simpa [Matrix.vecMul,dotProduct,Fin.sum_univ_two] using h.symm
  have dot : q (G 0)*w 0+q (G 1)*w 1=(m-d l)/r := by
    have h := (rem 2).trans (sums 2)
    simpa [w,Fin.sum_univ_two,Matrix.one_apply,show Fin.last 2=(2:Fin 3) by decide] using h
  have qsq (i : Fin 3) : q i^2=s i*(d i-d l)^2/v := by
    rw [show q i^2=Real.sqrt (s i)^2*(d i-d l)^2/r^2 by dsimp [q];ring,
      Real.sq_sqrt (sp i).le,rs]
  have all := Fin.sum_univ_succAbove (fun i => T i*s i*(d i-d l)^2) l
  simp only [sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_add,Fin.sum_univ_two] at all
  change X.det≠0 ∧ Q.trace=1+z ∧ Q 1 1=weakDiagonal s T d A l ∧ Q.det=minorValue s T A l
  refine ⟨unit,trace,?_,?_⟩
  · have form : Q 1 1=A*(q (G 0)*w 0+q (G 1)*w 1)^2+T (G 0)*q (G 0)^2+T (G 1)*q (G 1)^2 := by
      simp [Q,N,Matrix.mul_apply,Matrix.transpose_apply,row,Matrix.vecMulVec_apply,
        diagonal_apply,Fin.sum_univ_two,show (0:Fin 2)≠1 by decide];ring
    rw [form,dot,qsq,qsq,div_pow,rs,weakDiagonal,all]
    dsimp only [m,v,G];ring
  · have wnorm : w 0*w 0+w 1*w 1=1-s l := by simpa only [dotProduct,Fin.sum_univ_two] using norm
    have unitsq : X.det*X.det=s l := by
      have h := congrArg det gram
      rw [det_mul,det_transpose] at h
      rw [h]
      simp [det_fin_two,vecMulVec_apply,show (0:Fin 2)≠1 by decide]
      nlinarith only [wnorm]
    have detN : N.det=T (G 0)*T (G 1)+A*(s (G 0)*T (G 1)+s (G 1)*T (G 0)) := by
      simp [N,det_fin_two,vecMulVec_apply,diagonal_apply,show (0:Fin 2)≠1 by decide]
      rw [←ws,←ws];ring
    change (X⁻¹*N*X⁻¹ᵀ).det=_
    rw [det_mul,det_mul,det_transpose,det_nonsing_inv,detN]
    unfold minorValue
    dsimp only [G]
    rw [←unitsq,Ring.inverse_eq_inv'];ring

end
end VolumePaper.PairEnd.FiveWeak
