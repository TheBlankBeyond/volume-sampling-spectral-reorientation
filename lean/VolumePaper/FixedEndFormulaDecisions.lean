import VolumePaper.FixedEndFormulaOnset
import VolumePaper.FixedEndFormulaThreshold
import VolumePaper.FixedEndEffectiveAlgebraicity
import VolumePaper.FixedEndEffectiveFourNames
import VolumePaper.FixedEndIntegerHermiteExpr

namespace VolumePaper.FixedEnd
open NamedIntegerTerm NamedRealFormula VolumePaper.Model

def boundedOnsetFormula {V : Type} (k R S n : ℕ) (c d : NamedIntegerTerm V) : NamedRealFormula V :=
  .both
    (anyFin (R+1) (fun r => exOn (Fin r.val⊕Unit) (
      let a := fun i : Fin r.val => varA (Sum.inl i)
      .both (positiveVectorFormula a) (physicalOnsetFormula k n a c.up (varA (Sum.inr ()))))))
    (anyFin (S+1) (fun r => exOn (Fin r.val⊕Unit) (
      let a := fun i : Fin r.val => varA (Sum.inl i)
      .both (positiveVectorFormula a) (physicalOnsetFormula k n a (varA (Sum.inr ())) d.up))))

theorem bounded_onset_formula_holds {V : Type} (v : V→ℝ) (k R S n : ℕ) (c d : NamedIntegerTerm V) :
    holds v (boundedOnsetFormula k R S n c d) ↔ boundedPhysicalTest k R S n (c.value v) (d.value v) := by
  simp only [boundedOnsetFormula,holds,holds_anyFin,holds_exOn,positive_vector_formula_holds,
    physical_onset_formula_holds,value_up,value_varA,boundedPhysicalTest]
  apply and_congr
  · constructor
    · rintro ⟨r,w,ap,test⟩
      exact ⟨r,fun i => w (.inl i),w (.inr ()),ap,test⟩
    · rintro ⟨r,a,y,ap,test⟩
      exact ⟨r,Sum.elim a (fun _ => y),ap,test⟩
  · constructor
    · rintro ⟨r,w,ap,test⟩
      exact ⟨r,fun i => w (.inl i),w (.inr ()),ap,test⟩
    · rintro ⟨r,a,x,ap,test⟩
      exact ⟨r,Sum.elim a (fun _ => x),ap,test⟩

def dimensionFormula (k q n : ℕ) (error : NamedIntegerTerm Unit) : NamedRealFormula Unit :=
  let R := effectiveDirectCutoff k q
  let S := effectiveInverseCutoff k (effectiveWorkingSize k q)
  .both (.truth (decide (effectiveLowerOnset k q≤n))) (exOn Bool (
    let g := varA false
    let h := varA true
    .both (allOn Unit (equiv (less g.up (varA ())) (directCutFormula k R (varA ())))) (
    .both (allOn Unit (equiv (less h.up (varA ())) (inverseCutFormula k S (varA ()))))
      (boundedOnsetFormula k R S n (.add g error.up) (.add h error.up)))))

def dimensionSentence (k p q n : ℕ) : IntegerRealFormula 0 := atRationalFormula ((p:ℚ)/q) (dimensionFormula k q n (.var ()))
def directTrialSentence (k R : ℕ) (t : ℚ) : IntegerRealFormula 0 := atRationalFormula t (directCutFormula k R (.var ()))
def inverseTrialSentence (k R : ℕ) (t : ℚ) : IntegerRealFormula 0 := atRationalFormula t (inverseCutFormula k R (.var ()))

theorem dimension_sentence_holds (k p q n : ℕ) (v : Fin 0→ℝ) :
    IntegerRealFormula.holds v (dimensionSentence k p q n) ↔ dimensionTest k p q n := by
  rw [dimensionSentence,at_rational_formula_holds]
  simp only [dimensionFormula,holds,decide_eq_true_eq,holds_exOn,holds_allOn,holds_equiv,holds_less,
    direct_cut_formula_holds,inverse_cut_formula_holds,bounded_onset_formula_holds,value,value_up,value_varA,
    Rat.cast_div,Rat.cast_natCast,dimensionTest,directBoundedGraph,inverseBoundedGraph]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨z,d,i,onset⟩
    exact ⟨z false,z true,fun t => d (fun _ => t),fun t => i (fun _ => t),onset⟩
  · rintro ⟨g,h,d,i,onset⟩
    let z := fun b : Bool => if b then h else g
    exact ⟨z,fun t => d (t ()),fun t => i (t ()),onset⟩

abbrev OneVariableEliminator := (n : ℕ)→SignTestFormula (IntegerPolynomialExpr (n+1))→SignTestFormula (IntegerPolynomialExpr n)
def EliminatesOneVariable (E : OneVariableEliminator) : Prop :=
  ∀ n (p : SignTestFormula (IntegerPolynomialExpr (n+1))) (v : Fin n→ℝ),
    (E n p).interpret (fun a => SignType.sign (a.eval v))=true ↔
      ∃ t : ℝ,p.interpret (fun a => SignType.sign (a.eval (Fin.cases t v)))=true

private theorem integer_sign_real (z : ℤ) : SignType.sign z=SignType.sign (z:ℝ) := by
  rcases lt_trichotomy z 0 with h|h|h
  · rw [sign_neg h,sign_neg (by exact_mod_cast h : (z:ℝ)<0)]
  · simp [h]
  · rw [sign_pos h,sign_pos (by exact_mod_cast h : 0<(z:ℝ))]

theorem integer_sentence_decision (E : OneVariableEliminator) (h : EliminatesOneVariable E) (p : IntegerRealFormula 0) :
    IntegerRealFormula.decideSentence E p=true ↔ IntegerRealFormula.holds Fin.elim0 p := by
  rw [←IntegerRealFormula.eliminate_correct E h p Fin.elim0,IntegerRealFormula.decideSentence]
  have eq (a : IntegerPolynomialExpr 0) : SignType.sign (a.eval (Fin.elim0 : Fin 0→ℤ))=SignType.sign (a.eval (Fin.elim0 : Fin 0→ℝ)) := by
    rw [integer_sign_real]
    have aeq := IntegerPolynomialExpr.eval_hom (Int.castRingHom ℝ) (Fin.elim0 : Fin 0→ℤ) a
    change SignType.sign ((Int.castRingHom ℝ) (a.eval _))=_
    rw [aeq,show (fun j : Fin 0 => (Int.castRingHom ℝ) (j.elim0 : ℤ))=(Fin.elim0 : Fin 0→ℝ) from funext (fun j => j.elim0)]
  rw [(IntegerRealFormula.eliminate E p).interpret_congr (fun a _ => eq a)]

def fixedCountDecisionsFromElimination (E : OneVariableEliminator) : FixedCountDecisions where
  dimension k p q n := IntegerRealFormula.decideSentence E (dimensionSentence k p q n)
  directTrial k R t := IntegerRealFormula.decideSentence E (directTrialSentence k R t)
  inverseTrial k R t := IntegerRealFormula.decideSentence E (inverseTrialSentence k R t)
  physical n k t := IntegerRealFormula.decideSentence E (physicalCutSentence n k t)

theorem fixed_count_decisions_from_elimination_correct (E : OneVariableEliminator) (h : EliminatesOneVariable E) :
    (fixedCountDecisionsFromElimination E).Correct := by
  constructor
  · intro k p q n
    exact (integer_sentence_decision E h _).trans (dimension_sentence_holds _ _ _ _ _)
  · intro k R t
    exact (integer_sentence_decision E h _).trans ((at_rational_formula_holds _ _ _).trans (direct_cut_formula_holds _ _ _ _))
  · intro k R t
    exact (integer_sentence_decision E h _).trans ((at_rational_formula_holds _ _ _).trans (inverse_cut_formula_holds _ _ _ _))
  · intro n k hk t
    exact (integer_sentence_decision E h _).trans ((physical_cut_sentence_holds hk _ _).trans (finite_physical_polynomial_cuts hk t).1)

private theorem eliminated_formula_univariate (E : OneVariableEliminator) (h : EliminatesOneVariable E) (p : NamedRealFormula Unit) :
    let f : IntegerRealFormula 1 := p.compile (fun _ => 0)
    ∀ x : ℝ,(signTestToUnivariate (f.eliminate E)).holds x ↔ NamedRealFormula.holds (fun _ => x) p := by
  intro f x
  exact (sign_test_univariate_holds _ _).trans ((IntegerRealFormula.eliminate_correct E h f _).trans (compile_correct _ _ _))

theorem fixed_count_algebraic_from_elimination (E : OneVariableEliminator) (h : EliminatesOneVariable E)
    {k : ℕ} (hk : 0<k) (R S : ℕ) :
    IsAlgebraic ℤ (directInfimum k (Set.Iic R)) ∧ IsAlgebraic ℤ (inverseInfimum k (Set.Iic S)) := by
  let d := directCutFormula k R (.var ())
  let i := inverseCutFormula k S (.var ())
  exact bounded_infima_algebraic_of_eliminated_cuts hk R S _ _
    (fun t => (eliminated_formula_univariate E h d t).trans (direct_cut_formula_holds _ _ _ _))
    (fun t => (eliminated_formula_univariate E h i t).trans (inverse_cut_formula_holds _ _ _ _))

theorem finite_physical_algebraic_from_elimination (E : OneVariableEliminator) (h : EliminatesOneVariable E)
    {n k : ℕ} (hk : k<n) : IsAlgebraic ℤ (C n k) := by
  let p := finitePhysicalUpperFormula hk (.var ())
  exact finite_physical_algebraic_of_eliminated_cut hk _ (fun t =>
    (eliminated_formula_univariate E h p t).trans ((finite_physical_upper_formula_holds hk _ _).trans
      (finite_physical_polynomial_cuts hk t).1))

end VolumePaper.FixedEnd

