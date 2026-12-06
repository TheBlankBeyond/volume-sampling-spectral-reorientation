import VolumePaper.PairEndPlanarAbsorption
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators
noncomputable section

/-- The cross denominator of the collapsed exactly centered triangle,
with the original group leverage masses left fixed. -/
def collapseDen (α : Fin 3→ℝ) (g h l : Fin 3) : ℝ :=
  (1-2*α l)/(2*α g*α h)

theorem centered_vector_distortion (a b c : ℝ) (x₁ x₂ y₁ y₂ z₁ z₂ : ℝ)
    (ap : 0<a) (bp : 0<b) (sum : a+b+c=1)
    (e1 : a*x₁+b*y₁+c*z₁=0) (e2 : a*x₂+b*y₂+c*z₂=0) :
    (1-2*c)/(2*a*b)-(1-(x₁*y₁+x₂*y₂))=
      (a^2*(1-(x₁^2+x₂^2))+b^2*(1-(y₁^2+y₂^2))-c^2*(1-(z₁^2+z₂^2)))/(2*a*b) := by
  have den : 2*a*b≠0 := by positivity
  field_simp [den]
  nlinarith only [congrArg (fun z : ℝ => z^2) (show a*x₁+b*y₁=-(c*z₁) by linarith only [e1]),
    congrArg (fun z : ℝ => z^2) (show a*x₂+b*y₂=-(c*z₂) by linarith only [e2]),
    congrArg (fun z : ℝ => z^2) (show a+b=1-c by linarith only [sum]),sum]

theorem sum_of_three_distinct (g h l : Fin 3) (gh : g≠h) (gl : g≠l) (hl : h≠l) (f : Fin 3→ℝ) :
    ∑i,f i=f g+f h+f l := by
  classical
  have ew : Function.Bijective (![g,h,l] : Fin 3→Fin 3) := by
    apply Finite.injective_iff_bijective.mp
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [ne_comm]
  let E : Fin 3≃Fin 3 := Equiv.ofBijective _ ew
  rw [←E.sum_comp,Fin.sum_univ_three]
  rfl

theorem collapseDen_coreCost (p α : Fin 3→ℝ)
    (p1 : ∑i,p i=1) (α1 : ∑i,α i=1) (αp : ∀i,0<α i) (αs : ∀i,α i<1/2)
    (g h l : Fin 3) (gh : g≠h) (gl : g≠l) (hl : h≠l) :
    (p g/α g+p h/α h)/collapseDen α g h l=coreCost p (fun i => 1-2*α i) l := by
  let cv := sum_of_three_distinct g h l gh gl hl
  rw [cv] at p1 α1
  unfold collapseDen coreCost
  rw [cv]
  have nz : 1-2*α l≠0 := ne_of_gt (by linarith only [αs l])
  field_simp [(αp g).ne',(αp h).ne',nz]
  nlinarith only [congrArg (fun v => v*(1-2*α l)) p1,
    congrArg (fun v => v*p g) α1,congrArg (fun v => v*p h) α1]

/-- Normalized cross slacks bound the actual quotient after replacing its
denominator by that of the exact centered triangle. -/
theorem cross_cost_comparison (N W D D' c G δ L e E K : ℝ)
    (dpos : 0<D) (G0 : G*D=N-W)
    (ce : c*D'=N) (cn : 0≤c) (s : D'-D≤δ*L)
    (q : c*(δ*L)≤D*(E*L))
    (lower : D*(K*e)≤W) :
    G≤c+E*L-K*e := by
  apply le_of_mul_le_mul_left (a:=D) _ dpos
  nlinarith only [G0,ce,mul_le_mul_of_nonneg_left s cn,q,lower]

#print axioms centered_vector_distortion
#print axioms collapseDen_coreCost
#print axioms cross_cost_comparison
end
end VolumePaper.PairEnd
