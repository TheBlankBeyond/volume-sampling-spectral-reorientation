import VolumePaper.PairEndDirectTiltOrbit

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

/-- The recursive two-child Soules merge, including the off-diagonal signs
and full submatrix formula in the inherited child basis. -/
theorem tilted_covariance_merge {m : ℕ} (v : Fin (m+2) → ℝ) (Q : Square (m+1))
    (u w : ℝ) (norm : u^2+w^2=1) :
    let O := tiltedRows u w Q
    let K := orientation v O
    let D := orientation (fun i : Fin (m+1) => v i.succ) Q
    K 0 0=w^2*v 0+u^2*v 1 ∧
    (∀j : Fin (m+1), K 0 j.succ=(v 0-v 1)*w*u*Q j 0) ∧
    (∀i j : Fin (m+1),K i.succ j.succ=D i j+(v 0-v 1)*u^2*Q i 0*Q j 0) := by
  dsimp only
  constructor
  · simp [pairtail_orient_entry,tiltedRows,Fin.sum_univ_succ];ring
  constructor
  · intro j;simp [pairtail_orient_entry,tiltedRows,Fin.sum_univ_succ];ring
  · intro i j
    simp only [pairtail_orient_entry,tiltedRows,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ]
    change (Q i 0*u)*v 0*(Q j 0*u)+((Q i 0*w)*v 1*(Q j 0*w)+_) =
      Q i 0*v 1*Q j 0+_+(v 0-v 1)*u^2*Q i 0*Q j 0
    nlinarith only [congrArg (fun z => Q i 0*Q j 0*v 1*z) norm]

/-- A real orthogonal Soules basis on any positive decreasing list. The
leading eigenvector is strictly positive, the resulting covariance has
nonnegative entries, and each diagonal equals the total trace times the
corresponding squared Perron coordinate. -/
theorem soules_equalized_block (m : ℕ) (v : Fin (m+1) → ℝ) (pos : ∀i,0<v i)
    (ord : Antitone v) : ∃Q : Square (m+1), Orthogonal Q ∧ (∀i,0<Q i 0) ∧
      (∀i j,0≤orientation v Q i j) ∧ (∀i,orientation v Q i i=(∑j,v j)*(Q i 0)^2) := by
  induction m with
  | zero =>
    refine ⟨1,by simp [Orthogonal,Parseval],?_,?_,?_⟩
    · intro i
      have ez : i=0 := Fin.ext (by have h:=i.isLt;change i.val=0;omega)
      rw [ez];norm_num [Matrix.one_apply]
    · intro i j; fin_cases i;fin_cases j; simpa [orientation] using (pos 0).le
    · intro i
      have ez : i=0 := Fin.ext (by have h:=i.isLt;change i.val=0;omega)
      rw [ez];simp [orientation,Matrix.one_apply]
  | succ m ih =>
    let z := fun i : Fin (m+1) => v i.succ
    let a := v 0
    let b := v 1
    let T := ∑i,z i
    have ap : 0<a := pos _
    have bp : 0<b := pos _
    have tp : 0<T := sum_pos (fun i _ => pos _) univ_nonempty
    have ba : b≤a := ord (by change (0 : Fin (m+2))≤1;simp)
    have zp i : 0<z i := pos _
    have zs : Antitone z := fun i j hh => ord (by simpa using hh)
    obtain ⟨Q,hQ,pQ,nn,diag⟩ := ih z zp zs
    let u := Real.sqrt (T/(b+T))
    let w := Real.sqrt (b/(b+T))
    have U : u^2=T/(b+T) := Real.sq_sqrt (by positivity)
    have W : w^2=b/(b+T) := Real.sq_sqrt (by positivity)
    have up : 0<u := Real.sqrt_pos.mpr (by positivity)
    have wp : 0<w := Real.sqrt_pos.mpr (by positivity)
    have norm : u^2+w^2=1 := by rw [U,W,←add_div,add_comm T b,div_self (by positivity)]
    let O := tiltedRows u w Q
    obtain ⟨ho,_⟩ := tilted_rows_precision u w norm Q hQ v pos
    obtain ⟨main,cross,sub⟩ := tilted_covariance_merge v Q u w norm
    have sum : (∑i,v i)=a+T := Fin.sum_univ_succ _
    have D : 0<b+T := by positivity
    refine ⟨O,ho,?_,?_,?_⟩
    · intro i;refine Fin.cases wp (fun j => ?_) i
      exact mul_pos (pQ _) up
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · rw [show orientation v O 0 0=_ from main];positivity
      · rw [show orientation v O 0 j.succ=_ from cross j]
        have d : 0≤v 0-v 1 := sub_nonneg.mpr ba
        exact mul_nonneg (mul_nonneg (mul_nonneg d wp.le) up.le) (pQ j).le
      · have eq : orientation v O i.succ 0=orientation v O 0 i.succ :=
          congrFun (congrFun (orientation_posDef v pos O ho).isHermitian.eq 0) i.succ
        rw [eq,show orientation v O 0 i.succ=_ from cross i]
        have d : 0≤v 0-v 1 := sub_nonneg.mpr ba
        exact mul_nonneg (mul_nonneg (mul_nonneg d wp.le) up.le) (pQ i).le
      · rw [show orientation v O i.succ j.succ=_ from sub i j]
        have d : 0≤v 0-v 1 := sub_nonneg.mpr ba
        exact add_nonneg (nn i j) (mul_nonneg (mul_nonneg (mul_nonneg d (sq_nonneg _)) (pQ i).le) (pQ j).le)
    · intro i
      rw [sum]
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [show orientation v O 0 0=_ from main]
        change w^2*a+u^2*b=(a+T)*w^2
        rw [W,U];ring
      · rw [show orientation v O j.succ j.succ=_ from sub j j,show orientation z Q j j=_ from diag j]
        change T*(Q j 0)^2+(a-b)*u^2*Q j 0*Q j 0=(a+T)*(Q j 0*u)^2
        rw [mul_pow,U]; field_simp [D.ne'];ring

end
end VolumePaper.PairEnd

