import VolumePaper.FixedEndIntegerNewtonExpr
import Mathlib.Algebra.Polynomial.Eval.Coeff

namespace VolumePaper.FixedEnd
open Polynomial

/- Ascending coefficient lists. The operations act on any coefficient
syntax equipped with expressions for zero, addition and multiplication. -/
namespace CoefficientList
variable {A R : Type*}

def add (plus : A→A→A) : List A→List A→List A
  | [], b => b
  | a, [] => a
  | a::as, b::bs => plus a b :: add plus as bs

def mul (zero : A) (plus times : A→A→A) : List A→List A→List A
  | [], _ => []
  | a::as, bs => add plus (bs.map (times a)) (zero :: mul zero plus times as bs)

noncomputable def interpret [Semiring R] (value : A→R) : List A→R[X]
  | [] => 0
  | a::as => C (value a) + X * interpret value as

theorem interpret_add [CommSemiring R] (value : A→R) (plus : A→A→A)
    (h : ∀ a b,value (plus a b)=value a+value b) (as bs : List A) :
    interpret value (add plus as bs)=interpret value as+interpret value bs := by
  induction as generalizing bs with
  | nil => simp [add,interpret]
  | cons a as ih =>
    cases bs with
    | nil => simp [add,interpret]
    | cons b bs =>
      simp only [add,interpret,h,ih,map_add]
      ring

theorem interpret_map_mul [CommSemiring R] (value : A→R) (times : A→A→A)
    (h : ∀ a b,value (times a b)=value a*value b) (a : A) (bs : List A) :
    interpret value (bs.map (times a))=C (value a)*interpret value bs := by
  induction bs with
  | nil => simp [interpret]
  | cons b bs ih =>
    simp only [List.map_cons,interpret,h,ih,map_mul]
    ring

theorem interpret_mul [CommSemiring R] (value : A→R) (zero : A) (plus times : A→A→A)
    (z : value zero=0) (a : ∀ s t,value (plus s t)=value s+value t)
    (m : ∀ s t,value (times s t)=value s*value t) (as bs : List A) :
    interpret value (mul zero plus times as bs)=interpret value as*interpret value bs := by
  induction as with
  | nil => simp [mul,interpret]
  | cons x xs ih =>
    rw [mul,interpret_add value plus a,interpret_map_mul value times m]
    simp only [interpret,z,map_zero,zero_add,ih]
    ring

theorem interpret_map_neg [CommRing R] (value : A→R) (negate : A→A)
    (h : ∀ a,value (negate a)=-value a) (as : List A) :
    interpret value (as.map negate)=-interpret value as := by
  induction as with
  | nil => simp [interpret]
  | cons a as ih => simp [interpret,h,ih,add_comm]

theorem interpret_coeff [CommSemiring R] (value : A→R) (as : List A) (j : ℕ) :
    (interpret value as).coeff j=(as[j]?).elim 0 value := by
  induction as generalizing j with
  | nil => simp [interpret]
  | cons a as ih =>
    cases j with
    | zero => simp [interpret,coeff_add,coeff_X_mul]
    | succ j => simp [interpret,coeff_add,coeff_X_mul,ih]

end CoefficientList

namespace IntegerPolynomialExpr

/-- Expand with respect to the first variable, leaving integer expressions
in the remaining variables as coefficients. -/
def inFirst {n : ℕ} : IntegerPolynomialExpr (n+1)→List (IntegerPolynomialExpr n)
  | .constant a => [.constant a]
  | .variable i => Fin.cases [.constant 0,.constant 1] (fun j => [.variable j]) i
  | .add a b => CoefficientList.add .add (inFirst a) (inFirst b)
  | .neg a => (inFirst a).map .neg
  | .mul a b => CoefficientList.mul (.constant 0) .add .mul (inFirst a) (inFirst b)

theorem eval_inFirst {n : ℕ} {R : Type*} [CommRing R] (v : Fin n→R) (x : R)
    (e : IntegerPolynomialExpr (n+1)) :
    (CoefficientList.interpret (eval v) (inFirst e)).eval x=eval (Fin.cases x v) e := by
  induction e with
  | constant a => simp [inFirst,CoefficientList.interpret,eval]
  | «variable» i =>
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [inFirst,CoefficientList.interpret,eval]
  | add a b ha hb =>
    rw [inFirst,CoefficientList.interpret_add (eval v) IntegerPolynomialExpr.add (fun _ _ => rfl),
      Polynomial.eval_add,ha,hb,eval]
  | neg a ha =>
    rw [inFirst,CoefficientList.interpret_map_neg (eval v) IntegerPolynomialExpr.neg (fun _ => rfl),
      Polynomial.eval_neg,ha,eval]
  | mul a b ha hb =>
    rw [inFirst,CoefficientList.interpret_mul (eval v) (.constant 0) IntegerPolynomialExpr.add
      IntegerPolynomialExpr.mul (by simp [eval]) (fun _ _ => rfl) (fun _ _ => rfl),
      Polynomial.eval_mul,ha,hb,eval]

end IntegerPolynomialExpr

#print axioms CoefficientList.interpret_coeff
#print axioms IntegerPolynomialExpr.eval_inFirst
end VolumePaper.FixedEnd
