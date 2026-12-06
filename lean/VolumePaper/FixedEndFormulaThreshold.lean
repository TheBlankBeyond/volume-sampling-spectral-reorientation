import VolumePaper.FixedEndFormulaPhysical
import VolumePaper.FixedEndAlgebraicCuts

namespace VolumePaper.FixedEnd
open NamedIntegerTerm NamedRealFormula VolumePaper.Model
open scoped Polynomial

/-- Rational parameters enter a closed integer sentence by their unique
integer numerator and positive denominator. -/
def atRationalFormula (t : ℚ) (p : NamedRealFormula Unit) : IntegerRealFormula 0 :=
  let x : NamedIntegerTerm (Unit⊕PEmpty) := varA ()
  let F : NamedRealFormula PEmpty := exOn Unit (.both
    (equal (.mul x (.c t.den)) (.c t.num)) (p.rename Sum.inl))
  F.compile PEmpty.elim

theorem at_rational_formula_holds (t : ℚ) (p : NamedRealFormula Unit) (w : Fin 0→ℝ) :
    IntegerRealFormula.holds w (atRationalFormula t p) ↔ NamedRealFormula.holds (fun _ => (t:ℝ)) p := by
  rw [atRationalFormula,compile_correct]
  simp only [holds_exOn,NamedRealFormula.holds,holds_equal,NamedIntegerTerm.value,value_varA,Int.cast_natCast,holds_rename]
  have d : (t.den:ℝ)≠0 := by exact_mod_cast t.den_nz
  have val : (t:ℝ)=(t.num:ℝ)/t.den := by exact_mod_cast (Rat.num_div_den t).symm
  constructor
  · rintro ⟨a,eq,yes⟩
    have point : a ()=(t:ℝ) := val ▸ (eq_div_iff d).mpr eq
    have e : (Sum.elim a (fun j : PEmpty => w (j.elim)) ∘ Sum.inl)=fun _ : Unit => (t:ℝ) := by
      funext j
      cases j
      exact point
    rwa [e] at yes
  · intro h
    exact ⟨fun _ => (t:ℝ), (eq_div_iff d).mp val,h⟩

def physicalCutSentence (n k : ℕ) (t : ℚ) : IntegerRealFormula 0 :=
  if hk : k<n then atRationalFormula t (finitePhysicalUpperFormula hk (.var ())) else .qfree (.truth false)

theorem physical_cut_sentence_holds {n k : ℕ} (hk : k<n) (t : ℚ) (v : Fin 0→ℝ) :
    IntegerRealFormula.holds v (physicalCutSentence n k t) ↔ C n k<(t:ℝ) := by
  rw [physicalCutSentence,dif_pos hk,at_rational_formula_holds,finite_physical_upper_formula_holds]
  rfl

/-- Convert the single-coordinate output of elimination to univariate
integer-polynomial sign logic used to certify algebraic endpoints. -/
noncomputable def signTestToUnivariate : SignTestFormula (IntegerPolynomialExpr 1)→IntPolynomialSign
  | .truth b => if b then .eq0 0 else .not (.eq0 0)
  | .atom p s =>
    let q := p.eval (fun _ => (Polynomial.X : Polynomial ℤ))
    match s with
    | .neg => .lt0 q | .zero => .eq0 q | .pos => .lt0 (-q)
  | .both p q => .and (signTestToUnivariate p) (signTestToUnivariate q)
  | .either p q => .not (.and (.not (signTestToUnivariate p)) (.not (signTestToUnivariate q)))
  | .neg p => .not (signTestToUnivariate p)

theorem sign_test_univariate_holds (p : SignTestFormula (IntegerPolynomialExpr 1)) (x : ℝ) :
    (signTestToUnivariate p).holds x ↔ p.interpret (fun t => SignType.sign (t.eval (fun _ => x)))=true := by
  have evalPoly (t : IntegerPolynomialExpr 1) :
      Polynomial.aeval x (t.eval (fun _ => (Polynomial.X : Polynomial ℤ)))=t.eval (fun _ => x) := by
    induction t with
    | constant z => exact map_intCast _ _
    | «variable» i => exact Polynomial.aeval_X _
    | add a b ha hb => simp [IntegerPolynomialExpr.eval,ha,hb]
    | neg a ha => simp [IntegerPolynomialExpr.eval,ha]
    | mul a b ha hb => simp [IntegerPolynomialExpr.eval,ha,hb]
  induction p with
  | truth b => cases b <;> simp [signTestToUnivariate,IntPolynomialSign.holds,SignTestFormula.interpret]
  | atom t s =>
    cases s <;> simp [signTestToUnivariate,IntPolynomialSign.holds,SignTestFormula.interpret,evalPoly,
      SignType.neg_eq_neg_one,SignType.pos_eq_one,SignType.zero_eq_zero,sign_eq_neg_one_iff,sign_eq_one_iff,sign_eq_zero_iff]
  | both p q hp hq => simp [signTestToUnivariate,IntPolynomialSign.holds,SignTestFormula.interpret,hp,hq]
  | either p q hp hq =>
    simp only [signTestToUnivariate,IntPolynomialSign.holds,SignTestFormula.interpret,hp,hq,Bool.or_eq_true]
    tauto
  | neg p hp => simp [signTestToUnivariate,IntPolynomialSign.holds,SignTestFormula.interpret,hp]

end VolumePaper.FixedEnd

