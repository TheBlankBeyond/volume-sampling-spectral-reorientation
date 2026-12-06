import VolumePaper.FixedEndSymbolicDeterminant
import VolumePaper.FixedEndElimSampler

namespace VolumePaper.FixedEnd
open Polynomial
open IntegerPolynomialExpr

def integerCircuit (n : ℕ) : CoefficientCircuit (IntegerPolynomialExpr n) where
  integer := .constant
  add := .add
  mul := .mul
  neg := .neg

def integerCircuitEvaluation {n : ℕ} {R : Type*} [CommRing R] (v : Fin n→R) :
    (integerCircuit n).Evaluation R where
  value := eval v
  integer := fun _ => rfl
  add := fun _ _ => rfl
  mul := fun _ _ => rfl
  neg := fun _ => rfl

namespace SymbolicPolynomial
variable {n : ℕ}

abbrev Coefficients (n : ℕ) := List (IntegerPolynomialExpr n)

noncomputable def value {R : Type*} [CommRing R] (v : Fin n→R) (p : Coefficients n) : R[X] :=
  CoefficientList.interpret (eval v) p

def coeff (p : Coefficients n) (d : ℕ) : IntegerPolynomialExpr n :=
  p[d]?.getD (.constant 0)

theorem coeff_value {R : Type*} [CommRing R] (v : Fin n→R) (p : Coefficients n) (d : ℕ) :
    (coeff p d).eval v=(value v p).coeff d := by
  rw [value,CoefficientList.interpret_coeff,coeff]
  cases p[d]? <;> simp [IntegerPolynomialExpr.eval]

def derivative (p : Coefficients n) : Coefficients n :=
  p.tail.mapIdx (fun j a => .mul (.constant ((j:ℤ)+1)) a)

theorem value_derivative {R : Type*} [CommRing R] (v : Fin n→R) (p : Coefficients n) :
    value v (derivative p)=(value v p).derivative := by
  ext j
  rw [coeff_derivative,value,value,CoefficientList.interpret_coeff,CoefficientList.interpret_coeff,
    derivative,List.getElem?_mapIdx,List.getElem?_tail]
  cases p[j+1]? <;> simp [IntegerPolynomialExpr.eval,Int.cast_add,Int.cast_natCast,Int.cast_one,mul_comm]

def prod (ps : List (Coefficients n)) : Coefficients n :=
  (integerCircuit n).polynomial.prod ps

theorem value_prod {R : Type*} [CommRing R] (v : Fin n→R) (ps : List (Coefficients n)) :
    value v (prod ps)=(ps.map (value v)).prod :=
  (integerCircuit n).polynomial.value_prod ((integerCircuit n).polynomialEvaluation
    (integerCircuitEvaluation v)) ps

def sample (d : ℕ) (p : Coefficients n) : Coefficients n :=
  let C := (integerCircuit n).polynomial
  let X : Coefficients n := [.constant 0,.constant 1]
  let P' := derivative p
  C.mul p (C.add P' (C.mul X (C.add (C.mul X P')
    (C.neg (C.mul (C.integer ((d:ℤ)+1)) p)))))

/-- The executable sample polynomial has a real root in every sign
chamber of the input family, by the verified analytical sampler. -/
theorem value_sample (v : Fin n→ℝ) (p : Coefficients n) (d : ℕ)
    (hd : (value v p).natDegree=d) :
    value v (sample d p)=value v p*Elimination.criticalSampler (value v p) := by
  let S := (integerCircuit n).polynomial
  let E := (integerCircuit n).polynomialEvaluation (integerCircuitEvaluation v)
  have xx : E.value [.constant 0,.constant 1]=X := by
    simp [E,CoefficientCircuit.polynomialEvaluation,CoefficientList.interpret,integerCircuitEvaluation,
      IntegerPolynomialExpr.eval]
  have dd : E.value (derivative p)=(value v p).derivative := value_derivative v p
  change E.value (sample d p)=_
  unfold sample
  change E.value (S.mul p (S.add (derivative p) (S.mul [.constant 0,.constant 1]
    (S.add (S.mul [.constant 0,.constant 1] (derivative p))
      (S.neg (S.mul (S.integer ((d:ℤ)+1)) p))))))=_
  simp only [S,E.mul,E.add,E.neg,E.integer,xx,dd]
  simp only [Elimination.criticalSampler,hd,Int.cast_add,Int.cast_one,Int.cast_natCast,sub_eq_add_neg]
  rw [map_add,map_natCast,map_one]
  rfl

end SymbolicPolynomial

#print axioms SymbolicPolynomial.value_sample
end VolumePaper.FixedEnd
