import VolumePaper.PairEndDirectGroupedTrace
import VolumePaper.PairEndDirectLoads
import VolumePaper.MultiEndDirectOrientation

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- Embed the positive equalizing weights as squared entries of the final
column of one orthogonal group matrix. -/
theorem orthogonal_omission_axis {r : ℕ} (s : Fin (r+1) → ℝ) (pos : ∀i,0<s i) (total : ∑i,s i=1) :
    ∃V : Square (r+1),Orthogonal V ∧ ∀i,V i (Fin.last r)=Real.sqrt (s i) := by
  let J : Fin 1 ↪ Fin (r+1) := ⟨fun _ => Fin.last r,fun _ _ _ => Subsingleton.elim _ _⟩
  let U : RMat (r+1) 1 := fun i _ => Real.sqrt (s i)
  have p : Parseval U := by
    ext i j
    have ij : i=j := Subsingleton.elim _ _
    subst j
    change (∑ a,Real.sqrt (s a)*Real.sqrt (s a))=(1 : Square 1) i i
    simpa only [Real.mul_self_sqrt (pos _).le,Matrix.one_apply_eq] using total
  obtain ⟨V,hV,cols⟩ := extend_parseval J U p
  exact ⟨V,hV,fun i => cols i 0⟩

/-- Physical three- or four-group null direction equalizes the interpolation
cost of every possible missing group, allowing arbitrary unequal contrast loads. -/
theorem equalized_group_interpolation {r : ℕ} (T s : Fin (r+1) → ℝ) (A z : ℝ)
    (sp : ∀i,0<s i) (sumS : ∑i,s i=1) (mass : A+∑i,T i=1)
    (eqz : ∀i,(∑j,(A+T j)*s j)/s i=z+2*(A+T i)) :
    ∃ V : Square (r+1),Orthogonal V ∧ (∀i,V i (Fin.last r)=Real.sqrt (s i)) ∧
      ∀l : Fin (r+1), let X := V.submatrix l.succAbove Fin.castSucc
        let w := fun i => V (l.succAbove i) (Fin.last r)
        let G := A • vecMulVec w w+diagonal (T ∘ l.succAbove)
        X.det≠0 ∧ (X⁻¹*G*X⁻¹ᵀ).trace=1+z := by
  obtain ⟨V,orth,col⟩ := orthogonal_omission_axis s sp sumS
  refine ⟨V,orth,col,?_⟩
  intro l
  let X := V.submatrix l.succAbove Fin.castSucc
  let w := fun i => V (l.succAbove i) (Fin.last r)
  have ws (i) : w i*w i=s (l.succAbove i) := by
    simp [w,col,Real.mul_self_sqrt (sp _).le]
  have norm : w ⬝ᵥ w=1-s l := by
    change (∑i,w i*w i)=_
    simp only [ws]
    rw [Fin.sum_univ_succAbove _ l] at sumS
    linarith
  have gram : X*Xᵀ=1-vecMulVec w w := by
    ext i j
    have H := congrArg (fun M : Square (r+1) => M (l.succAbove i) (l.succAbove j))
      (show V*Vᵀ=1 from mul_eq_one_comm.mp orth)
    change (∑a,V (l.succAbove i) a*V (l.succAbove j) a)=(1:Square (r+1)) _ _ at H
    rw [Fin.sum_univ_castSucc] at H
    simp only [Matrix.one_apply,Fin.succAbove_right_inj] at H
    change (∑a : Fin r,V (l.succAbove i) a.castSucc*V (l.succAbove j) a.castSucc)=
      (1:Square r) i j-V (l.succAbove i) (Fin.last r)*V (l.succAbove j) (Fin.last r)
    simpa only [eq_sub_iff_add_eq,Matrix.one_apply] using H
  obtain ⟨unit,tr⟩ := rank_one_interpolation_trace X w (T ∘ l.succAbove) (s l) A (sp l) norm gram
  refine ⟨unit,tr.trans ?_⟩
  have Z := (div_eq_iff (sp l).ne').mp (eqz l)
  have full : (∑j,(A+T j)*s j)=A+∑j,T j*s j := by
    simp_rw [add_mul,sum_add_distrib,←mul_sum,sumS,mul_one]
  rw [full,Fin.sum_univ_succAbove (fun j => T j*s j) l] at Z
  rw [Fin.sum_univ_succAbove T l] at mass
  simp only [Function.comp_apply,pow_two,ws]
  rw [add_div' _ _ _ (sp l).ne',div_eq_iff (sp l).ne']
  nlinarith only [Z,congrArg (fun x : ℝ => x*s l) mass]

end
end VolumePaper.PairEnd
