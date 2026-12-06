import VolumePaper.FixedEndSingleRootFormula
import VolumePaper.FixedEndLookupAtoms
import VolumePaper.FixedEndElimStrata

namespace VolumePaper.FixedEnd.Elimination
open SymbolicPolynomial SignTestFormula

def univariateFamily {n : ℕ} (F : SignTestFormula (IntegerPolynomialExpr (n+1))) :
    Fin F.atoms.length→Coefficients n :=
  fun i => IntegerPolynomialExpr.inFirst (F.atoms.get i)

def admittedPatterns {n : ℕ} (F : SignTestFormula (IntegerPolynomialExpr (n+1))) :
    List (Fin F.atoms.length→SignType) :=
  (allSigns F.atoms.length).filter (fun σ => F.interpret (assignedObservation F.atoms σ))

def stratumElimination {n : ℕ} (F : SignTestFormula (IntegerPolynomialExpr (n+1)))
    (tags : Fin F.atoms.length→Option ℕ) : SignTestFormula (IntegerPolynomialExpr n) :=
  let Q := univariateFamily F
  let P := stratumSample Q tags
  let d := 2*stratumDegree tags+1
  (stratumCondition Q tags).both (compileOr ((admittedPatterns F).map fun σ => rootSignsFormula d P Q σ))

/-- Quantifier elimination for one real variable with integer
coefficients, by finite degree strata and Hermite sign counts. -/
def eliminateIntegerVariable (n : ℕ) (F : SignTestFormula (IntegerPolynomialExpr (n+1))) :
    SignTestFormula (IntegerPolynomialExpr n) :=
  compileOr ((degreeTags (univariateFamily F)).map (stratumElimination F))

theorem eliminate_integer_variable_correct
    (n : ℕ) (F : SignTestFormula (IntegerPolynomialExpr (n+1))) (v : Fin n→ℝ) :
    (eliminateIntegerVariable n F).interpret (fun a => SignType.sign (a.eval v))=true ↔
      ∃ t : ℝ,F.interpret (fun a => SignType.sign (a.eval (Fin.cases t v)))=true := by
  let Q := univariateFamily F
  let read (t : ℝ) (a : IntegerPolynomialExpr (n+1)) := SignType.sign (a.eval (Fin.cases t v))
  have input (t : ℝ) (i : Fin F.atoms.length) :
      SignType.sign ((value v (Q i)).eval t)=read t (F.atoms.get i) := by
    unfold read Q univariateFamily value
    rw [IntegerPolynomialExpr.eval_inFirst]
  rw [eliminateIntegerVariable,interpret_compileOr]
  constructor
  · rintro ⟨f,hf,hTr⟩
    obtain ⟨tags,_,rfl⟩ := List.mem_map.mp hf
    rw [stratumElimination,interpret,Bool.and_eq_true,interpret_compileOr] at hTr
    obtain ⟨test,hT,hacc⟩ := hTr.2
    obtain ⟨σ,hσ,rfl⟩ := List.mem_map.mp hT
    have data := stratum_sample_spec Q tags v hTr.1
    obtain ⟨y,_,hs⟩ := (root_signs_formula_correct v (2*stratumDegree tags+1) (stratumSample Q tags)
      Q σ data.1 data.2.1).mp hacc
    have eq (i : Fin F.atoms.length) : read y (F.atoms.get i)=σ i := (input y i).symm.trans (hs i)
    exact ⟨y,(formula_assigned_observations σ (read y) eq) ▸ (List.mem_filter.mp hσ).2⟩
  · rintro ⟨t,h⟩
    obtain ⟨tags,hm,passes⟩ := stratum_exists Q v
    have data := stratum_sample_spec Q tags v passes
    let σ (i : Fin F.atoms.length) := read t (F.atoms.get i)
    have accepted : σ∈admittedPatterns F := by
      refine List.mem_filter.mpr ⟨allSigns_complete _,?_⟩
      rw [formula_assigned_observations σ (read t) (fun _ => rfl)]
      exact h
    obtain ⟨y,hy,hs⟩ := data.2.2 t
    have test := (root_signs_formula_correct v (2*stratumDegree tags+1) (stratumSample Q tags)
      Q σ data.1 data.2.1).mpr ⟨y,hy,fun i => (hs i).trans (input t i)⟩
    refine ⟨stratumElimination F tags,List.mem_map.mpr ⟨tags,hm,rfl⟩,?_⟩
    rw [stratumElimination,interpret,Bool.and_eq_true,interpret_compileOr]
    exact ⟨passes,_,List.mem_map.mpr ⟨σ,accepted,rfl⟩,test⟩

#print axioms eliminate_integer_variable_correct
end VolumePaper.FixedEnd.Elimination
