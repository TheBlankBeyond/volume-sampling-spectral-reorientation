import VolumePaper.FixedEndSymbolicDegrees

namespace VolumePaper.FixedEnd.SymbolicPolynomial
open Polynomial Finset SignTestFormula
open scoped BigOperators

variable {n a : ℕ}

private def coordinateAssignments {S : Type*} : {a : ℕ}→(Fin a→List S)→List (Fin a→S)
  | 0,_ => [Fin.elim0]
  | a+1,choices => (choices 0).flatMap (fun x =>
      (coordinateAssignments (fun i : Fin a => choices i.succ)).map (fun y => Fin.cases x y))

private theorem mem_coordinate_assignments {S : Type*} {a : ℕ}
    (choices : Fin a→List S) (d : Fin a→S) :
    d∈coordinateAssignments choices ↔ ∀ i,d i∈choices i := by
  induction a with
  | zero =>
    have e : d=Fin.elim0 := funext fun i => i.elim0
    simp [coordinateAssignments,e]
  | succ a ih =>
    rw [coordinateAssignments,List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact Fin.cases hx (fun i => (ih _ _).mp hy i)
    · intro h
      refine ⟨d 0,h 0,List.mem_map.mpr ⟨fun i => d i.succ,(ih _ _).mpr (fun i => h i.succ),?_⟩⟩
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

/-- Enumerate only the exact degrees allowed by each coefficient list,
including the vanishing family member. -/
def degreeTags (Q : Fin a→Coefficients n) : List (Fin a→Option ℕ) :=
  coordinateAssignments (fun i => none::(List.range (Q i).length).map some)

theorem mem_degree_tags (Q : Fin a→Coefficients n) (d : Fin a→Option ℕ) :
    d∈degreeTags Q ↔ ∀ i,match d i with | none => True | some j => j<(Q i).length := by
  rw [degreeTags,mem_coordinate_assignments]
  apply forall_congr'
  intro i
  cases d i <;> simp

def stratumCondition (Q : Fin a→Coefficients n) (d : Fin a→Option ℕ) : SignTestFormula (IntegerPolynomialExpr n) :=
  compileAnd (List.ofFn (fun i => degreeCondition (Q i) (d i)))

def stratumDegree (d : Fin a→Option ℕ) : ℕ := (List.ofFn (fun i => (d i).getD 0)).sum

def stratumProduct (Q : Fin a→Coefficients n) (d : Fin a→Option ℕ) : Coefficients n :=
  prod (List.ofFn (fun i => match d i with | none => [.constant 1] | some _ => Q i))

def stratumSample (Q : Fin a→Coefficients n) (d : Fin a→Option ℕ) : Coefficients n :=
  sample (stratumDegree d) (stratumProduct Q d)

theorem stratum_condition_correct (Q : Fin a→Coefficients n) (d : Fin a→Option ℕ) (v : Fin n→ℝ) :
    (stratumCondition Q d).interpret (fun x => SignType.sign (x.eval v))=true ↔
      ∀ i,match d i with | none => value v (Q i)=0 | some j => value v (Q i)≠0 ∧ (value v (Q i)).natDegree=j := by
  rw [stratumCondition,interpret_compileAnd]
  constructor
  · intro h i
    exact (degreeCondition_correct v (Q i) (d i)).mp (h _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  · intro h p hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
    exact (degreeCondition_correct v (Q i) (d i)).mpr (h i)

theorem stratum_exists (Q : Fin a→Coefficients n) (v : Fin n→ℝ) :
    ∃ d∈degreeTags Q,(stratumCondition Q d).interpret (fun x => SignType.sign (x.eval v))=true := by
  classical
  let d (i : Fin a) := if value v (Q i)=0 then none else some (value v (Q i)).natDegree
  refine ⟨d,(mem_degree_tags Q d).mpr ?_,(stratum_condition_correct Q d v).mpr ?_⟩
  · intro i
    by_cases h : value v (Q i)=0
    · simp [d,h]
    · simp only [d,if_neg h]
      have bound := degree_lt_length v (Q i)
      rw [degree_eq_natDegree h] at bound
      exact_mod_cast bound
  · intro i
    by_cases z : value v (Q i)=0 <;> simp [d,z]

private noncomputable def selected (Q : Fin a→Coefficients n) (d : Fin a→Option ℕ) (v : Fin n→ℝ) (i : Fin a) : ℝ[X] :=
  match d i with | none => 1 | some _ => value v (Q i)

private theorem product_value (Q : Fin a→Coefficients n) (d : Fin a→Option ℕ) (v : Fin n→ℝ) :
    value v (stratumProduct Q d)=∏ i,selected Q d v i := by
  rw [stratumProduct,value_prod,List.map_ofFn,List.prod_ofFn]
  apply prod_congr rfl
  intro i _
  cases e : d i <;> simp [e,selected,value,CoefficientList.interpret,IntegerPolynomialExpr.eval]

private theorem critical_degree (P : ℝ[X]) (hp : P≠0) :
    (Elimination.criticalSampler P).natDegree=P.natDegree+1 := by
  have nz : (Elimination.criticalSampler P).coeff (P.natDegree+1)≠0 := by
    rw [Elimination.criticalSampler_top_coeff]
    exact neg_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)
  apply le_antisymm _ (le_natDegree_of_ne_zero nz)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  cases j with
  | zero => omega
  | succ j =>
    have q : P.coeff j=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have r : P.coeff (j+1+1)=0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [Elimination.criticalSampler,coeff_add,coeff_X_mul,coeff_sub,Elimination.X_derivative_coeff,
      coeff_C_mul,coeff_derivative,q,r]
    simp

private theorem degree_product {ι : Type*} (s : Finset ι) (p : ι→ℝ[X]) (good : ∀ i∈s,p i≠0) :
    (∏ i∈s,p i).natDegree=∑ i∈s,(p i).natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t no ih =>
    have v := good j (mem_insert_self _ _)
    have w := fun i (hi : i∈t) => good i (mem_insert_of_mem hi)
    rw [prod_insert no,sum_insert no,natDegree_mul v (prod_ne_zero_iff.mpr w),ih w]

/-- Every point of the real line has the same complete input sign vector as
a real root of the computed nonzero polynomial of the stated exact degree. -/
theorem stratum_sample_spec (Q : Fin a→Coefficients n) (d : Fin a→Option ℕ) (v : Fin n→ℝ)
    (h : (stratumCondition Q d).interpret (fun x => SignType.sign (x.eval v))=true) :
    let S := value v (stratumSample Q d)
    S≠0 ∧ S.natDegree=2*stratumDegree d+1 ∧ ∀ x : ℝ,∃ y : ℝ,S.eval y=0 ∧
      ∀ i,SignType.sign ((value v (Q i)).eval y)=SignType.sign ((value v (Q i)).eval x) := by
  let p := selected Q d v
  let P := ∏ i,p i
  let D := stratumDegree d
  have matchD := (stratum_condition_correct Q d v).mp h
  have each (i : Fin a) : p i≠0 ∧ (p i).natDegree=(d i).getD 0 := by
    have hi := matchD i
    cases e : d i with
    | none => simp [p,selected,e]
    | some j => simpa [p,selected,e] using (show value v (Q i)≠0 ∧ (value v (Q i)).natDegree=j by simpa only [e] using hi)
  have nz : P≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (each i).1)
  have deg : P.natDegree=D := by
    dsimp only [D]
    rw [show P.natDegree=∑ i,(p i).natDegree from degree_product univ p (fun i _ => (each i).1),stratumDegree,List.sum_ofFn]
    exact sum_congr rfl (fun i _ => (each i).2)
  have pv : value v (stratumProduct Q d)=P := product_value Q d v
  have sv : value v (stratumSample Q d)=P*Elimination.criticalSampler P := by
    rw [stratumSample,value_sample v _ _ (by rw [pv]; exact deg),pv]
  let t := Elimination.sample_all_chambers p (fun i => (each i).1)
  refine ⟨by rw [sv]; exact t.1,?_,?_⟩
  · rw [sv,natDegree_mul nz (Elimination.criticalSampler_ne_zero nz),critical_degree P nz,deg]
    dsimp [D]; omega
  · intro x
    obtain ⟨y,root,sign⟩ := t.2 x
    refine ⟨y,by rw [sv]; exact root,fun i => ?_⟩
    have hi := matchD i
    cases e : d i with
    | none =>
      have zero : value v (Q i)=0 := by simpa only [e] using hi
      simp [zero]
    | some j => simpa [p,selected,e] using sign i

theorem stratum_root_pattern_iff (Q : Fin a→Coefficients n) (d : Fin a→Option ℕ) (v : Fin n→ℝ)
    (h : (stratumCondition Q d).interpret (fun x => SignType.sign (x.eval v))=true) (s : Fin a→SignType) :
    (∃ x : ℝ,∀ i,SignType.sign ((value v (Q i)).eval x)=s i) ↔
      ∃ y : ℝ,(value v (stratumSample Q d)).eval y=0 ∧ ∀ i,SignType.sign ((value v (Q i)).eval y)=s i := by
  constructor
  · rintro ⟨x,sx⟩
    obtain ⟨y,root,sy⟩ := (stratum_sample_spec Q d v h).2.2 x
    exact ⟨y,root,fun i => (sy i).trans (sx i)⟩
  · rintro ⟨y,_,sy⟩
    exact ⟨y,sy⟩

end VolumePaper.FixedEnd.SymbolicPolynomial

