import VolumePaper.PairEndInverse

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model

/-- A real three-row Parseval core, with positive replication proportions,
has a strict two-omission merit on any two unequal limiting atoms within
the central window. All three nonsingular cross-pair costs are included. -/
theorem unequal_two_atom_core {a : ℝ} (h₁ : 1/2<a) (h₂ : a≤2/3) :
    ∃ (U : RMat 3 2) (p : Fin 3 → ℝ), Parseval U ∧
      (∀ i, 0<p i) ∧ (∑ i, p i)=1 ∧ ∀ i j : Fin 3, i≠j →
      let d := fun q => a*(U q 0)^2+(1-a)*(U q 1)^2
      let M := a*(1-a)*(U i 0*U j 1-U i 1*U j 0)^2
      0<M ∧ 2/3 < a*(1-a)*(p i*d j+p j*d i)/M := by
  let u := (Real.sqrt 6)⁻¹
  let v := (Real.sqrt 2)⁻¹
  let U : RMat 3 2 := fun i j => if j=0 then (if i=0 then 2*u else -u)
    else if i=0 then 0 else if i=1 then v else -v
  let d := 2*a/3
  let s := (3-2*a)/6
  let P := (2*s-d)/(4*s-d)
  let p : Fin 3 → ℝ := ![P,(1-P)/2,(1-P)/2]
  have uu : u^2=1/6 := by norm_num [u,inv_pow,Real.sq_sqrt]
  have vv : v^2=1/2 := by norm_num [v,inv_pow,Real.sq_sqrt]
  have pU : Parseval U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U,Matrix.mul_apply,transpose_apply,Fin.sum_univ_three,Matrix.one_apply,
        show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;>
      nlinarith only [uu,vv]
  have hden : 0<4*s-d := by dsimp [s,d]; linarith
  have hP0 : 0<P := div_pos (by dsimp [s,d]; linarith) hden
  have hP1 : P<1 := (div_lt_one hden).2 (by dsimp [s,d]; linarith)
  have dt (i : Fin 3) : a*(U i 0)^2+(1-a)*(U i 1)^2 = if i=0 then d else s := by
    fin_cases i <;> norm_num [U,d,s,mul_pow,uu,vv] <;> ring
  have area (i j : Fin 3) (hij : i≠j) : (U i 0*U j 1-U i 1*U j 0)^2=1/3 := by
    have huv : u^2*v^2=1/12 := by rw [uu,vv]; norm_num
    fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) |
      (norm_num [U] <;> nlinarith only [huv])
  have eq : P*s+(1-P)/2*d=(1-P)*s := by
    have hp : P*(4*s-d)=2*s-d := div_mul_cancel₀ _ hden.ne'
    linarith only [hp]
  have strict : 2/9 < (1-P)*s := by
    have hdiff : 3*s-1≠0 := by dsimp [s]; linarith
    have hsum : 2*s+d=1 := by dsimp [s,d]; ring
    rw [show 1-P=2*s/(4*s-d) by
      apply (eq_div_iff hden.ne').2
      have hp : P*(4*s-d)=2*s-d := div_mul_cancel₀ _ hden.ne'
      linarith only [hp],
      div_mul_eq_mul_div,lt_div_iff₀ hden]
    nlinarith only [sq_pos_of_ne_zero hdiff,hsum]
  refine ⟨U,p,pU,?_,?_,?_⟩
  · intro i; fin_cases i <;> norm_num [p] <;> linarith
  · simp [p,Fin.sum_univ_three]; ring
  · intro i j hij
    dsimp only
    rw [area i j hij,dt i,dt j]
    have hab : 0<a*(1-a) := mul_pos (by linarith) (by linarith)
    refine ⟨by positivity,?_⟩
    have hcost : 2/9 < p i*(if j=0 then d else s)+p j*(if i=0 then d else s) := by
      fin_cases i <;> fin_cases j <;>
        first | exact False.elim (hij rfl) | (norm_num [p] <;> linarith only [eq,strict])
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith only [mul_lt_mul_of_pos_left hcost hab]

end VolumePaper.PairEnd

