import VolumePaper.FixedEndIntegerNewtonExpr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace VolumePaper.FixedEnd

/-- A quotient of integer polynomial expressions, together with the extra
nonzero constraints retained when taking reciprocals and substituting. -/
structure IntegerRationalExpr (n : ℕ) where
  numerator : IntegerPolynomialExpr n
  denominator : IntegerPolynomialExpr n
  guards : List (IntegerPolynomialExpr n)

namespace IntegerRationalExpr
variable {m n : ℕ}

def poly (p : IntegerPolynomialExpr n) : IntegerRationalExpr n := ⟨p,.constant 1,[]⟩

def eval {K : Type*} [Field K] (v : Fin n→K) (x : IntegerRationalExpr n) : K :=
  x.numerator.eval v / x.denominator.eval v

def valid {K : Type*} [Field K] (v : Fin n→K) (x : IntegerRationalExpr n) : Prop :=
  x.denominator.eval v≠0 ∧ ∀ p∈x.guards,p.eval v≠0

def add (x y : IntegerRationalExpr n) : IntegerRationalExpr n :=
  ⟨.add (.mul x.numerator y.denominator) (.mul y.numerator x.denominator),
    .mul x.denominator y.denominator, x.guards++y.guards⟩

def neg (x : IntegerRationalExpr n) : IntegerRationalExpr n := { x with numerator := .neg x.numerator }

def mul (x y : IntegerRationalExpr n) : IntegerRationalExpr n :=
  ⟨.mul x.numerator y.numerator,.mul x.denominator y.denominator,x.guards++y.guards⟩

def inv (x : IntegerRationalExpr n) : IntegerRationalExpr n :=
  ⟨x.denominator,x.numerator,x.denominator::x.guards⟩

def div (x y : IntegerRationalExpr n) : IntegerRationalExpr n := x.mul y.inv

def signPolynomial (x : IntegerRationalExpr n) : IntegerPolynomialExpr n := .mul x.numerator x.denominator

def validPolynomials (x : IntegerRationalExpr n) : List (IntegerPolynomialExpr n) := x.denominator::x.guards

section Field
variable {K : Type*} [Field K] (v : Fin n→K)

theorem valid_iff_polynomials (x : IntegerRationalExpr n) :
    x.valid v ↔ ∀ p∈x.validPolynomials,p.eval v≠0 := by simp [valid,validPolynomials]

@[simp] theorem valid_poly (p : IntegerPolynomialExpr n) : (poly p).valid v := by
  simp [valid,poly,IntegerPolynomialExpr.eval]

@[simp] theorem eval_poly (p : IntegerPolynomialExpr n) : (poly p).eval v=p.eval v := by
  simp [eval,poly,IntegerPolynomialExpr.eval]

theorem valid_add (x y : IntegerRationalExpr n) : (x.add y).valid v ↔ x.valid v ∧ y.valid v := by
  simp [valid,add,IntegerPolynomialExpr.eval,or_imp,forall_and]
  tauto

theorem valid_neg (x : IntegerRationalExpr n) : x.neg.valid v ↔ x.valid v := Iff.rfl

theorem valid_mul (x y : IntegerRationalExpr n) : (x.mul y).valid v ↔ x.valid v ∧ y.valid v := by
  simp [valid,mul,IntegerPolynomialExpr.eval,or_imp,forall_and]
  tauto

theorem valid_inv (x : IntegerRationalExpr n) : x.inv.valid v ↔ x.valid v ∧ x.eval v≠0 := by
  simp [inv,valid,eval]
  tauto

theorem valid_div (x y : IntegerRationalExpr n) :
    (x.div y).valid v ↔ x.valid v ∧ y.valid v ∧ y.eval v≠0 := by rw [div,valid_mul,valid_inv]

theorem eval_add (x y : IntegerRationalExpr n) (hx : x.valid v) (hy : y.valid v) :
    (x.add y).eval v=x.eval v+y.eval v := by
  simp only [eval,add,IntegerPolynomialExpr.eval]
  field_simp [hx.1,hy.1]

@[simp] theorem eval_neg (x : IntegerRationalExpr n) : x.neg.eval v = -(x.eval v) := by
  simp [eval,neg,IntegerPolynomialExpr.eval,neg_div]

@[simp] theorem eval_mul (x y : IntegerRationalExpr n) : (x.mul y).eval v=x.eval v*y.eval v := by
  simp [eval,mul,IntegerPolynomialExpr.eval,div_mul_div_comm]

@[simp] theorem eval_inv (x : IntegerRationalExpr n) : x.inv.eval v=(x.eval v)⁻¹ := by
  simp [eval,inv]

@[simp] theorem eval_div (x y : IntegerRationalExpr n) : (x.div y).eval v=x.eval v/y.eval v := by
  simp [div,div_eq_mul_inv]

theorem eval_zero_iff (x : IntegerRationalExpr n) (hx : x.valid v) :
    x.eval v=0 ↔ x.numerator.eval v=0 := by simp [eval,hx.1]

theorem sign_polynomial_identity (x : IntegerRationalExpr n) (hx : x.valid v) :
    x.signPolynomial.eval v=x.eval v*(x.denominator.eval v)^2 := by
  simp only [signPolynomial,IntegerPolynomialExpr.eval,eval]
  field_simp [hx.1]

end Field

section Ordered
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (v : Fin n→K)

theorem sign_polynomial_pos (x : IntegerRationalExpr n) (hx : x.valid v) :
    0<x.signPolynomial.eval v ↔ 0<x.eval v := by
  rw [sign_polynomial_identity v x hx,mul_pos_iff_of_pos_right (sq_pos_of_ne_zero hx.1)]

theorem sign_polynomial_neg (x : IntegerRationalExpr n) (hx : x.valid v) :
    x.signPolynomial.eval v<0 ↔ x.eval v<0 := by
  rw [sign_polynomial_identity v x hx,←zero_mul ((x.denominator.eval v)^2),
    mul_lt_mul_iff_left₀ (sq_pos_of_ne_zero hx.1),zero_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem sign_polynomial_zero (x : IntegerRationalExpr n) (hx : x.valid v) :
    x.signPolynomial.eval v=0 ↔ x.eval v=0 := by
  rw [sign_polynomial_identity v x hx]
  simp [hx.1]

end Ordered

/-- Substitute rational coordinates into an arbitrary integer polynomial.
The syntax is computable and every nonzero denominator is retained. -/
def substitute (a : Fin n→IntegerRationalExpr m) : IntegerPolynomialExpr n→IntegerRationalExpr m
  | .constant z => poly (.constant z)
  | .variable i => a i
  | .add x y => (substitute a x).add (substitute a y)
  | .neg x => (substitute a x).neg
  | .mul x y => (substitute a x).mul (substitute a y)

theorem substitute_valid_eval {K : Type*} [Field K] (v : Fin m→K) (a : Fin n→IntegerRationalExpr m)
    (ha : ∀ i,(a i).valid v) (p : IntegerPolynomialExpr n) :
    (substitute a p).valid v ∧ (substitute a p).eval v=p.eval (fun i => (a i).eval v) := by
  induction p with
  | constant z => exact ⟨valid_poly _ _,eval_poly _ _⟩
  | «variable» i => exact ⟨ha i,rfl⟩
  | add p q hp hq =>
    exact ⟨(valid_add _ _ _).mpr ⟨hp.1,hq.1⟩,(eval_add _ _ _ hp.1 hq.1).trans (congrArg₂ HAdd.hAdd hp.2 hq.2)⟩
  | neg p hp => exact ⟨(valid_neg _ _).mpr hp.1,(eval_neg _ _).trans (congrArg Neg.neg hp.2)⟩
  | mul p q hp hq =>
    exact ⟨(valid_mul _ _ _).mpr ⟨hp.1,hq.1⟩,(eval_mul _ _ _).trans (congrArg₂ HMul.hMul hp.2 hq.2)⟩

/-- Rational substitution carries forward all original division restrictions,
including the restrictions needed to evaluate guards of the outer expression. -/
def compose (x : IntegerRationalExpr n) (a : Fin n→IntegerRationalExpr m) : IntegerRationalExpr m :=
  let y := (substitute a x.numerator).div (substitute a x.denominator)
  {y with guards:=y.guards++x.guards.flatMap (fun p =>
    let z := substitute a p
    z.numerator::z.validPolynomials)}

theorem compose_valid_eval {K : Type*} [Field K] (v : Fin m→K) (a : Fin n→IntegerRationalExpr m)
    (ha : ∀ i,(a i).valid v) (x : IntegerRationalExpr n) :
    ((x.compose a).valid v ↔ x.valid (fun i => (a i).eval v)) ∧
      (x.compose a).eval v=x.eval (fun i => (a i).eval v) := by
  let u := fun i => (a i).eval v
  have rep p := substitute_valid_eval v a ha p
  have guard p : (∀ q∈(substitute a p).numerator::(substitute a p).validPolynomials,q.eval v≠0) ↔
      p.eval u≠0 := by
    rw [List.forall_mem_cons,←valid_iff_polynomials]
    rw [and_iff_left (rep p).1]
    exact not_congr (((eval_zero_iff _ _ (rep p).1).symm).trans (by rw [(rep p).2]))
  let y := (substitute a x.numerator).div (substitute a x.denominator)
  have yd : y.valid v ↔ x.denominator.eval u≠0 := by
    simp only [y,valid_div,(rep _).1,true_and,(rep _).2,u]
  have ye : y.eval v=x.eval u := by
    change ((substitute a x.numerator).div (substitute a x.denominator)).eval v = _
    rw [eval_div,(rep _).2,(rep _).2]
    rfl
  constructor
  · change (y.denominator.eval v≠0 ∧ ∀ p∈y.guards++x.guards.flatMap _,p.eval v≠0) ↔ _
    rw [List.forall_mem_append,←and_assoc]
    change (y.valid v ∧ _) ↔ _
    rw [yd,List.forall_mem_flatMap]
    simp only [guard,valid,u]
  · exact ye

/-- Executable list of polynomial nonvanishing checks for a rational input. -/
def validAtRational (x : IntegerRationalExpr n) (v : Fin n→ℚ) : Bool :=
  x.validPolynomials.all (fun p => decide (p.eval v≠0))

theorem valid_at_rational_iff (x : IntegerRationalExpr n) (v : Fin n→ℚ) :
    x.validAtRational v=true ↔ x.valid v := by
  rw [valid_iff_polynomials]
  simp [validAtRational]

end IntegerRationalExpr
end VolumePaper.FixedEnd

