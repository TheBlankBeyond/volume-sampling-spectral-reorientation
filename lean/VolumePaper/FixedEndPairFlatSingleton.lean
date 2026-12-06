import VolumePaper.DiffuseTree
import VolumePaper.PairTailSpectralData

namespace VolumePaper.FixedEnd.PairLocal
open Matrix Finset VolumePaper.Model VolumePaper.Diffuse
open scoped BigOperators

private def rotateTail (n : ℕ) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.lastCases 0 Fin.succ
  invFun := Fin.cases (Fin.last n) Fin.castSucc
  left_inv := Fin.lastCases (by simp) (fun j => by simp)
  right_inv := Fin.cases (by simp) (fun j => by simp)

private def fixZero {n : ℕ} (e : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.cases 0 (fun j => (e j).succ)
  invFun := Fin.cases 0 (fun j => (e.symm j).succ)
  left_inv := Fin.cases rfl (fun j => by simp)
  right_inv := Fin.cases rfl (fun j => by simp)

private theorem joined_orthogonal {n : ℕ} (P Q : ℝ) (unit : P^2+Q^2=1)
    (O : Square (n+1)) (hO : Orthogonal O) : Orthogonal (join P Q O) := by
  have H := mul_eq_one_comm.mp (show Oᵀ*O=1 from hO)
  have row (i j : Fin (n+1)) :
      O i 0*O j 0+∑ t : Fin n,O i t.succ*O j t.succ=if i=j then 1 else 0 := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,Fin.sum_univ_succ]
      using congrArg (fun M : Square (n+1) => M i j) H
  apply mul_eq_one_comm.mp
  ext i j
  change (∑ t,join P Q O i t*join P Q O j t)=if i=j then 1 else 0
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simpa [join,pow_two] using unit
  · simp only [join,Fin.cases_zero,Fin.cases_succ,zero_mul,Finset.sum_const_zero,add_zero,
      if_neg (Ne.symm j.succ_ne_zero)]; ring
  · simp only [join,Fin.cases_zero,Fin.cases_succ,mul_zero,Finset.sum_const_zero,add_zero,
      Fin.succ_ne_zero,if_false]; ring
  · simp only [join,Fin.cases_succ,Fin.cases_zero,Fin.succ_inj]
    nlinarith only [row i j,congrArg (fun z : ℝ => z*O i 0*O j 0) unit]

/-- Append a singleton physical row. The last eigenweight is assigned to
the new contrast, and every other contrast retains its original label. -/
theorem extend_flat_singleton {n : ℕ} (O : Square (n+1)) (ho : Orthogonal O)
    (flat : ∀i,O i 0=1/Real.sqrt (n+1:ℕ)) (u : Fin (n+1)→ℝ) :
    ∃ Q : Square (n+2),Orthogonal Q ∧ (∀i,Q i 0=1/Real.sqrt (n+2:ℕ)) ∧
    (∀ i : Fin (n+1),((n+2:ℕ):ℝ)*(∑j,u j*(Q i.succ j.succ)^2)=
      u (Fin.last n)/((n+1:ℕ):ℝ)+((n+2:ℕ):ℝ)*(∑j : Fin n,u j.castSucc*(O i j.succ)^2)) ∧
    ((n+2:ℕ):ℝ)*(∑j,u j*(Q 0 j.succ)^2)=((n+1:ℕ):ℝ)*u (Fin.last n) := by
  let a : ℝ := (n+1:ℕ)
  let b : ℝ := (n+2:ℕ)
  have ap : 0<a := by dsimp [a]; positivity
  have bp : 0<b := by dsimp [b]; positivity
  have ab : a+1=b := by dsimp [a,b]; push_cast; ring
  let P := 1/Real.sqrt b
  let S := Real.sqrt a/Real.sqrt b
  have p2 : P^2=1/b := by simp [P,Real.sq_sqrt bp.le]
  have s2 : S^2=a/b := by dsimp only [S]; rw [div_pow,Real.sq_sqrt ap.le,Real.sq_sqrt bp.le]
  have unit : P^2+S^2=1 := by rw [p2,s2,←add_div,add_comm 1 a,ab,div_self bp.ne']
  let J := join P S O
  let e := fixZero (rotateTail n)
  let Q := J.submatrix (Equiv.refl _) e
  have orth : Orthogonal Q := by
    change Qᵀ*Q=1
    rw [show Q=J.submatrix (Equiv.refl _) e from rfl,transpose_submatrix,submatrix_mul_equiv,
      show Jᵀ*J=1 from joined_orthogonal P S unit O ho,submatrix_one_equiv]
  have e0 : e 0=0 := rfl
  have ek (i : Fin n) : e i.castSucc.succ=i.succ.succ := by simp [e,fixZero,rotateTail]
  have last : e (Fin.last n).succ=(0 : Fin (n+1)).succ := by
    change ((rotateTail n) (Fin.last n)).succ=_
    have rr : rotateTail n (Fin.last n)=0 := by simp [rotateTail]
    rw [rr]
  have sr : S*(1/Real.sqrt a)=P := by dsimp [S,P]; field_simp [Real.sqrt_ne_zero'.mpr ap]
  refine ⟨Q,orth,?_,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · rfl
    · change S*O k 0=P
      rw [flat]; exact sr
  · intro i
    rw [Fin.sum_univ_castSucc]
    simp only [Q,submatrix_apply,Equiv.refl_apply,ek,last,J,join,Fin.cases_succ,Fin.cases_zero,flat]
    change b*((∑j : Fin n,u j.castSucc*(O i j.succ)^2)+u (Fin.last n)*(-P*(1/Real.sqrt a))^2)=_
    rw [mul_add,mul_pow,neg_sq,p2,div_pow,one_pow,Real.sq_sqrt ap.le]
    change _=u (Fin.last n)/a+b*_
    field_simp
    ring
  · rw [Fin.sum_univ_castSucc]
    simp only [Q,submatrix_apply,Equiv.refl_apply,ek,last,J,join,Fin.cases_succ,Fin.cases_zero,
      zero_pow (by decide : 2≠0),mul_zero,sum_const_zero,zero_add,s2]
    change b*(u (Fin.last n)*(a/b))=a*u _
    field_simp

end VolumePaper.FixedEnd.PairLocal

