import VolumePaper.PairEndAtoms

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model

/-- The constant-diagonal three-atom core is an actual orthogonal orbit
point. Its complementary minors are strictly ordered in the direction of a
first/second row rotation, and their three triangle inequalities are strict. -/
theorem distinct_three_atom_core {a b c : ℝ} (hc : 0<c) (hbc : c<b)
    (hab : b<a) (hhi : a≤2/3) (hs : a+b+c=1) :
    ∃ (U : RMat 3 3) (x : ℝ),
      Parseval U ∧ 0<x ∧
      let μ : ℝ := 1/3
      let C := fun i j => a*(U i 0*U j 0)+b*(U i 1*U j 1)+c*(U i 2*U j 2)
      let m := μ^2-x^2
      let M := μ^2-(μ-b)^2
      let e := a*b+a*c+b*c
      (∀i,C i i=μ) ∧ C 0 1=x ∧ C 0 2=x ∧ C 1 2=μ-b ∧
      0<m ∧ m<M ∧ M<e/2 ∧ 2*m+M=e := by
  let μ : ℝ := 1/3
  have hμa : μ<a := by dsimp [μ]; linarith
  have hcμ : c<μ := by dsimp [μ]; linarith
  have hac : 0<a-c := sub_pos.mpr (hbc.trans hab)
  let u := Real.sqrt ((μ-c)/(a-c))
  let v := Real.sqrt ((a-μ)/(a-c))
  let y := (Real.sqrt 2)⁻¹
  have pu : 0<u := Real.sqrt_pos.2 (div_pos (sub_pos.mpr hcμ) hac)
  have pv : 0<v := Real.sqrt_pos.2 (div_pos (sub_pos.mpr hμa) hac)
  have py : 0<y := by dsimp [y]; positivity
  have uu : u^2=(μ-c)/(a-c) := Real.sq_sqrt (by positivity)
  have vv : v^2=(a-μ)/(a-c) := Real.sq_sqrt (by positivity)
  have yy : y^2=1/2 := by norm_num [y,inv_pow,Real.sq_sqrt]
  have eu : u^2*(a-c)=μ-c := by rw [uu]; exact div_mul_cancel₀ _ hac.ne'
  have ev : v^2*(a-c)=a-μ := by rw [vv]; exact div_mul_cancel₀ _ hac.ne'
  have uv : u^2+v^2=1 := by rw [uu,vv,←add_div]; exact (div_eq_one_iff_eq hac.ne').2 (by ring)
  let U : RMat 3 3 := fun i j =>
    if i=0 then (if j=0 then u else if j=1 then 0 else -v)
    else if j=0 then v*y else if j=1 then (if i=1 then y else -y) else u*y
  let x := (a-c)*u*v*y
  have hx : 0<x := by dsimp [x]; positivity
  have pU : Parseval U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U,Matrix.mul_apply,transpose_apply,Fin.sum_univ_three,Matrix.one_apply,
        show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;>
      ring_nf <;> try rw [yy] <;> nlinarith only [uv]
  let C (i j : Fin 3) := a*(U i 0*U j 0)+b*(U i 1*U j 1)+c*(U i 2*U j 2)
  have diag (i : Fin 3) : C i i=μ := by
    fin_cases i <;> norm_num [C,U,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;>
      ring_nf
    all_goals try rw [yy]
    all_goals nlinarith only [eu,ev,congrArg (fun r : ℝ => c*r) uv,hs,show 3*μ=1 by norm_num [μ]]
  have c01 : C 0 1=x := by norm_num [C,U,x,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]; ring
  have c02 : C 0 2=x := by norm_num [C,U,x,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]; ring
  have c12 : C 1 2=μ-b := by
    norm_num [C,U,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
    ring_nf
    rw [yy]
    nlinarith only [ev,congrArg (fun r : ℝ => c*r) uv,hs,show 3*μ=1 by norm_num [μ]]
  have xx : 2*x^2=(μ-c)*(a-μ) := by
    dsimp [x]
    rw [mul_pow,mul_pow,mul_pow,yy]
    calc
      _ = (u^2*(a-c))*(v^2*(a-c)) := by ring
      _ = _ := by rw [eu,ev]
  let m := μ^2-x^2
  let M := μ^2-(μ-b)^2
  let e := a*b+a*c+b*c
  have heq : 2*m+M=e := by
    dsimp [m,M,e,μ] at *
    nlinarith only [xx,congrArg (fun r : ℝ => b*r) hs,hs]
  have hdiff : 2*(M-m)=(a-b)*(b-c) := by
    dsimp [m,M,μ] at *
    nlinarith only [xx,congrArg (fun r : ℝ => b*r) hs,hs]
  have hM : M<e/2 := by
    have rhs : b*(μ-b)<a*c := calc
      _ ≤ b*c := mul_le_mul_of_nonneg_left (by dsimp [μ]; linarith) (hc.trans hbc).le
      _ < _ := mul_lt_mul_of_pos_right hab hc
    dsimp [M,e,μ] at *
    nlinarith only [rhs,congrArg (fun r : ℝ => b*r) hs]
  have hpos : 0<m := by
    have he : 0<e := by dsimp [e]; have hb := hc.trans hbc; have ha := hb.trans hab; positivity
    linarith only [heq,hM,he]
  have hlt : m<M := by linarith only [hdiff,mul_pos (sub_pos.mpr hab) (sub_pos.mpr hbc)]
  exact ⟨U,x,pU,hx,diag,c01,c02,c12,hpos,hlt,hM,heq⟩

end VolumePaper.PairEnd

