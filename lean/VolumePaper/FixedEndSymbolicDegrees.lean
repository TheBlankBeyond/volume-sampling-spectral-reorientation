import VolumePaper.FixedEndSymbolicSampler
import VolumePaper.FixedEndFiniteSignTables

namespace VolumePaper.FixedEnd.SymbolicPolynomial
open Polynomial SignTestFormula
variable {n : ℕ}

theorem coeff_eq_zero_beyond {R : Type*} [CommRing R] (v : Fin n→R)
    (p : Coefficients n) {d : ℕ} (hd : p.length≤d) : (value v p).coeff d=0 := by
  rw [value,CoefficientList.interpret_coeff,List.getElem?_eq_none hd]
  rfl

theorem degree_lt_length {R : Type*} [CommRing R] (v : Fin n→R) (p : Coefficients n) :
    (value v p).degree<p.length := by
  by_cases h : value v p=0
  · simp [h]
  · have b : (value v p).natDegree<p.length := by
      by_contra! large
      have z := coeff_eq_zero_beyond v p large
      rw [coeff_natDegree,leadingCoeff_eq_zero] at z
      exact h z
    rw [degree_eq_natDegree h]
    exact_mod_cast b

/-- The zero-polynomial stratum is encoded by `none`. The other strata
are encoded by their exact nonnegative degree. -/
def degreeCondition (p : Coefficients n) (d : Option ℕ) :
    SignTestFormula (IntegerPolynomialExpr n) :=
  let coeffZero (i : ℕ) := SignTestFormula.atom (coeff p i) 0
  match d with
  | none => compileAnd ((List.range p.length).map coeffZero)
  | some k => .both (.neg (coeffZero k)) <|
      compileAnd (((List.range p.length).filter (fun j => k<j)).map coeffZero)

theorem degreeCondition_correct (v : Fin n→ℝ) (p : Coefficients n) (d : Option ℕ) :
    (degreeCondition p d).interpret (fun a => SignType.sign (a.eval v))=true ↔
      match d with
      | none => value v p=0
      | some k => value v p≠0 ∧ (value v p).natDegree=k := by
  have z (j : ℕ) :
      (SignTestFormula.atom (coeff p j) 0).interpret (fun a => SignType.sign (a.eval v))=true ↔
        (value v p).coeff j=0 := by
    simp only [interpret,decide_eq_true_eq,coeff_value,sign_eq_zero_iff]
  cases d with
  | none =>
    simp only [degreeCondition,interpret_compileAnd,List.mem_map,forall_exists_index,and_imp,
      forall_apply_eq_imp_iff₂,List.mem_range,z]
    constructor
    · intro f
      ext j
      by_cases h : j<p.length
      · simpa only [coeff_zero] using f j h
      · simpa only [coeff_zero] using coeff_eq_zero_beyond v p (Nat.le_of_not_gt h)
    · intro h j _
      rw [h,coeff_zero]
  | some k =>
    let read := fun a : IntegerPolynomialExpr n => SignType.sign (a.eval v)
    let zeroAt := fun j => SignTestFormula.atom (coeff p j) 0
    let upper := ((List.range p.length).filter (fun j => k<j)).map zeroAt
    change ((!interpret read (zeroAt k)) && interpret read (compileAnd upper))=true ↔ _
    rw [Bool.and_eq_true,interpret_compileAnd]
    have nziff : (!interpret read (zeroAt k))=true ↔ (value v p).coeff k≠0 := by
      change (!interpret read (zeroAt k))=true ↔ ¬((value v p).coeff k=0)
      have iffZero : interpret read (zeroAt k)=true ↔ (value v p).coeff k=0 := z k
      rw [←iffZero]
      cases interpret read (zeroAt k) <;> decide
    rw [nziff]
    constructor
    · rintro ⟨nz,hh⟩
      have nn : value v p≠0 := by intro h; rw [h,coeff_zero] at nz; exact nz rfl
      refine ⟨nn,le_antisymm ?_ (le_natDegree_of_ne_zero nz)⟩
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j kj
      by_cases h : j<p.length
      · exact (z j).mp (hh (zeroAt j) (List.mem_map.mpr ⟨j,
          List.mem_filter.mpr ⟨List.mem_range.mpr h,decide_eq_true kj⟩,rfl⟩))
      · exact coeff_eq_zero_beyond v p (Nat.le_of_not_gt h)
    · rintro ⟨nz,dk⟩
      refine ⟨by rw [←dk,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr nz,?_⟩
      intro q hq
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
      apply (z j).mpr
      exact coeff_eq_zero_of_natDegree_lt (dk.trans_lt (of_decide_eq_true (List.mem_filter.mp hj).2))

#print axioms degreeCondition_correct
end VolumePaper.FixedEnd.SymbolicPolynomial
