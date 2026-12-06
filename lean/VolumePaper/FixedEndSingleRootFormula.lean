import VolumePaper.FixedEndHermiteSignatureCircuit
import VolumePaper.FixedEndElimIntegerRootCount
import VolumePaper.FixedEndElimTernary
import VolumePaper.FixedEndSymbolicDegrees

namespace VolumePaper.FixedEnd.Elimination
open Polynomial SymbolicPolynomial SignCircuit IntegerRationalExpr Finset
open scoped BigOperators

def profilePolynomial {m a : ℕ} (Q : Fin a→Coefficients m) (e : Fin a→Fin 3) :
    Coefficients m :=
  SymbolicPolynomial.prod ((List.finRange a).map fun j =>
    SymbolicPolynomial.prod (List.replicate (e j).val (Q j)))

theorem profile_polynomial_value {m a : ℕ} (v : Fin m→ℝ) (Q : Fin a→Coefficients m)
    (e : Fin a→Fin 3) :
    value v (profilePolynomial Q e)=∏ j,(value v (Q j))^(e j).val := by
  rw [profilePolynomial,value_prod,List.map_map]
  simp only [Function.comp_def,value_prod,List.map_replicate,List.prod_replicate]
  rfl

def profileCharacteristic {m a : ℕ} (r : ℕ) (P : Coefficients m)
    (Q : Fin a→Coefficients m) (e : Fin a→Fin 3) : Coefficients m :=
  let q := profilePolynomial Q e
  hermiteCharacteristic r q.length (fun j => poly (coeff P j)) (fun j => poly (coeff q j))

def querySlots {m a : ℕ} (r : ℕ) (P : Coefficients m) (Q : Fin a→Coefficients m) :
    Fin ((3^a)*(r+1))→IntegerPolynomialExpr m := fun i =>
  let f := finProdFinEquiv.symm i
  coeff (profileCharacteristic r P Q ((ternaryProfileEquiv a).symm f.1)) f.2.val

def queryOfSlots {a : ℕ} (r : ℕ) (f : Fin ((3^a)*(r+1))→SignType) (e : Fin a→Fin 3) : ℤ :=
  signedVariationCount r fun j =>
    if h : j<r+1 then f (finProdFinEquiv ((ternaryProfileEquiv a) e,⟨j,h⟩)) else 0

def rootSignsFormula {m a : ℕ} (r : ℕ) (P : Coefficients m) (Q : Fin a→Coefficients m)
    (σ : Fin a→SignType) : SignTestFormula (IntegerPolynomialExpr m) :=
  indexedTruthTable ((3^a)*(r+1)) (querySlots r P Q)
    (fun f => integerRootAcceptance σ (queryOfSlots r f))

theorem signedVariationCount_congr {r : ℕ} {p q : ℕ→SignType}
    (h : ∀ j<r+1,p j=q j) : signedVariationCount r p=signedVariationCount r q := by
  dsimp only [signedVariationCount]
  congr 1 <;> congr 1 <;> congr 1 <;> apply List.map_congr_left <;>
    intro j hj <;> have hh := h j (List.mem_range.mp (List.mem_reverse.mp hj)) <;> rw [hh]

/-- Construct a quantifier-free integer polynomial test for whether the
polynomial of fixed degree r has a root with the requested signs. -/
theorem root_signs_formula_correct {m a : ℕ} (v : Fin m→ℝ) (r : ℕ)
    (P : Coefficients m) (Q : Fin a→Coefficients m) (σ : Fin a→SignType)
    (hp : value v P≠0) (hr : (value v P).natDegree=r) :
    (rootSignsFormula r P Q σ).interpret (fun x => SignType.sign (x.eval v))=true ↔
      ∃ x : ℝ,(value v P).eval x=0 ∧ ∀ i,SignType.sign ((value v (Q i)).eval x)=σ i := by
  unfold rootSignsFormula
  rw [interpret_indexedTruthTable]
  apply integer_root_acceptance_correct _ hp (fun j => value v (Q j)) σ
  intro e
  let q := profilePolynomial Q e
  have main := hermite_characteristic_query v
    (fun j => poly (coeff P j)) (fun j => poly (coeff q j))
    (value v P) (value v q) hp hr (degree_lt_length v q)
    (fun _ _ => valid_poly _ _) (fun _ _ => valid_poly _ _)
    (fun j _ => (eval_poly _ _).trans (coeff_value v P j))
    (fun j _ => (eval_poly _ _).trans (coeff_value v q j))
  rw [profile_polynomial_value] at main
  refine (congrArg (fun z : ℤ => (z:ℝ)) ?_).trans main
  unfold queryOfSlots
  apply signedVariationCount_congr
  intro j hj
  simp only [dif_pos hj,querySlots,Equiv.symm_apply_apply]
  rfl

#print axioms root_signs_formula_correct
end VolumePaper.FixedEnd.Elimination
