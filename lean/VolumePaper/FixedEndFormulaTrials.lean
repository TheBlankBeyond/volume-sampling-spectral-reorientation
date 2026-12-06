import VolumePaper.FixedEndFormulaGames
import VolumePaper.FixedEndEffectiveDimension

namespace VolumePaper.FixedEnd
open Matrix Finset MvPolynomial VolumePaper.Model NamedIntegerTerm NamedRealFormula
open scoped BigOperators

def unitCoefficientTerm {V : Type} {r : ℕ} (a : Fin r→NamedIntegerTerm V) (k : ℕ) : NamedIntegerTerm V :=
  sumType (↑((range (r+1)).filter (fun j => j≤k))) (fun j =>
    .mul (.c (k.descFactorial j.val)) (sumType (↑((univ : Finset (Fin r)).powersetCard j.val)) (fun s =>
      prodType s.val (fun i => a i.val))))

theorem unit_coefficient_term_value {V : Type} {r : ℕ} (v : V→ℝ) (a : Fin r→NamedIntegerTerm V) (k : ℕ) :
    (unitCoefficientTerm a k).value v=unitCoefficientValue (fun i => (a i).value v) k := by
  simp only [unitCoefficientTerm,value_sumType,value_prodType,value,Int.cast_natCast,
    unitCoefficientValue,unitCoefficientPolynomial,map_sum,map_prod,map_mul,map_natCast,MvPolynomial.eval₂Hom_X']
  let T := (range (r+1)).filter (fun j => j≤k)
  let A := fun i => (a i).value v
  have product (I : Finset (Fin r)) : (∏ i : I,A i.val)=∏ i∈I,A i := Finset.prod_coe_sort I A
  have total (j : ℕ) : (∑ I : ↑((univ : Finset (Fin r)).powersetCard j),∏ i : I.val,A i.val)=
      ∑ I∈(univ : Finset (Fin r)).powersetCard j,∏ i∈I,A i := by
    simp_rw [product]
    exact Finset.sum_coe_sort ((univ : Finset (Fin r)).powersetCard j) (fun I => ∏ i∈I,A i)
  change (∑ j : T,(k.descFactorial j.val:ℝ)*(∑ I : ↑((univ : Finset (Fin r)).powersetCard j.val),∏ i : I.val,A i.val))=_
  simp_rw [total]
  exact Finset.sum_coe_sort T (fun j => (k.descFactorial j:ℝ)*∑ I∈(univ : Finset (Fin r)).powersetCard j,∏ i∈I,A i)

def directTrialFormula {V : Type} {r : ℕ} (k : ℕ) (a : Fin r→NamedIntegerTerm V) (c : NamedIntegerTerm V) : NamedRealFormula V :=
  exOn (Unit⊕Fin r) (
    let g := varA (Sum.inl ())
    let d := fun j : Fin r => varA (Sum.inr j)
    let A := fun j => (a j).up
    .both (allFin r (fun i => equal (.mul (A i) (d i)) (.c 1))) (.both
      (allOn Unit (equiv (less g.up (varA ())) (lawGameFormula ((r+1).choose 2) k false (fun i => (d i).up) (varA ()))))
      (less (.mul (.add (.c 1) g) (unitCoefficientTerm A k)) (.mul c.up (unitCoefficientTerm A (k+1))))))

theorem direct_trial_formula_holds {V : Type} {r : ℕ} (v : V→ℝ) (k : ℕ) (a : Fin r→NamedIntegerTerm V) (c : NamedIntegerTerm V) :
    holds v (directTrialFormula k a c) ↔ directPolynomialTrial k (fun i => (a i).value v) (c.value v) := by
  simp only [directTrialFormula,holds_exOn,holds,holds_allFin,holds_equal,holds_allOn,holds_equiv,holds_less,
    law_game_formula_holds,unit_coefficient_term_value,value,value_varA,value_up,Int.cast_one,modePolynomial,
    Bool.false_eq_true,if_false,directPolynomialTrial]
  constructor
  · rintro ⟨w,eq,game,cmp⟩
    exact ⟨fun i => w (.inr i),w (.inl ()),eq,fun t => game (fun _ => t),cmp⟩
  · rintro ⟨d,g,h,game,cmp⟩
    exact ⟨Sum.elim (fun _ => g) d,h,fun t => game (t ()),cmp⟩

def inverseTrialFormula {V : Type} {r : ℕ} (k : ℕ) (a : Fin r→NamedIntegerTerm V) (c : NamedIntegerTerm V) : NamedRealFormula V :=
  exOn (Unit⊕Fin r) (
    let g := varA (Sum.inl ())
    let b := fun j : Fin r => varA (Sum.inr j)
    let A := fun j => (a j).up
    .both (allFin r (fun i => .both (le (.c 0) (b i)) (equal (.mul (b i) (b i)) (A i)))) (.both
      (if r=0 then equal g (.c k) else allOn Unit (equiv (less g.up (varA ()))
        (lawGameFormula ((r+1).choose 2+1) k true (fun i => (b i).up) (varA ()))))
      (less (.mul g (unitCoefficientTerm A k)) (.mul c.up (.mul (.c k) (unitCoefficientTerm A (k-1)))))))

theorem inverse_trial_formula_holds {V : Type} {r : ℕ} (v : V→ℝ) (k : ℕ) (a : Fin r→NamedIntegerTerm V) (c : NamedIntegerTerm V) :
    holds v (inverseTrialFormula k a c) ↔ inversePolynomialTrial k (fun i => (a i).value v) (c.value v) := by
  simp only [inverseTrialFormula,holds_exOn,holds,holds_allFin,holds_equal,holds_le,holds_less,
    unit_coefficient_term_value,value,value_varA,value_up,Int.cast_zero,Int.cast_natCast,inversePolynomialTrial,←sq]
  by_cases h : r=0
  · simp only [if_pos h,holds_equal,value,value_varA,Int.cast_natCast]
    constructor
    · rintro ⟨w,eq,game,cmp⟩
      exact ⟨fun i => w (.inr i),w (.inl ()),eq,game,cmp⟩
    · rintro ⟨b,g,eq,game,cmp⟩
      exact ⟨Sum.elim (fun _ => g) b,eq,game,cmp⟩
  · simp only [if_neg h,holds_allOn,holds_equiv,holds_less,law_game_formula_holds,value_varA,value_up,modePolynomial,if_true]
    constructor
    · rintro ⟨w,eq,game,cmp⟩
      exact ⟨fun i => w (.inr i),w (.inl ()),eq,fun t => game (fun _ => t),cmp⟩
    · rintro ⟨b,g,eq,game,cmp⟩
      exact ⟨Sum.elim (fun _ => g) b,eq,fun t => game (t ()),cmp⟩

def positiveVectorFormula {V : Type} {r : ℕ} (a : Fin r→NamedIntegerTerm V) : NamedRealFormula V :=
  allFin r (fun i => less (.c 0) (a i))
def antitoneFormula {V : Type} {r : ℕ} (a : Fin r→NamedIntegerTerm V) : NamedRealFormula V :=
  allFin r (fun i => allFin r (fun j => if i≤j then le (a j) (a i) else .truth true))

@[simp] theorem positive_vector_formula_holds {V : Type} {r : ℕ} (v : V→ℝ) (a : Fin r→NamedIntegerTerm V) :
    holds v (positiveVectorFormula a) ↔ ∀ i,0<(a i).value v := by simp [positiveVectorFormula,value]
@[simp] theorem antitone_formula_holds {V : Type} {r : ℕ} (v : V→ℝ) (a : Fin r→NamedIntegerTerm V) :
    holds v (antitoneFormula a) ↔ Antitone (fun i => (a i).value v) := by
  simp only [antitoneFormula,holds_allFin]
  constructor
  · intro h i j ij
    have b := h i j
    rw [if_pos ij] at b
    exact (holds_le _ _ _).mp b
  · intro h i j
    by_cases ij : i≤j
    · rw [if_pos ij]
      exact (holds_le _ _ _).mpr (h ij)
    · rw [if_neg ij]
      rfl

def directCutFormula {V : Type} (k R : ℕ) (t : NamedIntegerTerm V) : NamedRealFormula V :=
  either (less (.c 1) t) (anyFin (R+1) (fun r => if 0<r.val then exOn (Fin r.val)
    (.both (positiveVectorFormula varA) (.both (antitoneFormula varA) (directTrialFormula k varA t.up))) else .truth false))

def inverseCutFormula {V : Type} (k R : ℕ) (t : NamedIntegerTerm V) : NamedRealFormula V :=
  anyFin (R+1) (fun r => exOn (Fin r.val) (.both (positiveVectorFormula varA) (inverseTrialFormula k varA t.up)))

theorem direct_cut_formula_holds {V : Type} (k R : ℕ) (v : V→ℝ) (t : NamedIntegerTerm V) :
    holds v (directCutFormula k R t) ↔ 1<t.value v ∨ ∃ (r : Fin (R+1)) (a : Fin r.val→ℝ),
      0<r.val ∧ (∀ i,0<a i) ∧ Antitone a ∧ directPolynomialTrial k a (t.value v) := by
  simp only [directCutFormula,holds_either,holds_less,value,Int.cast_one,holds_anyFin]
  apply or_congr_right
  constructor
  · rintro ⟨r,h⟩
    split at h
    next hr =>
      simp only [holds_exOn,holds,positive_vector_formula_holds,antitone_formula_holds,direct_trial_formula_holds,
        value_varA,value_up] at h
      obtain ⟨a,positive,ant,game⟩ := h
      exact ⟨r,a,hr,positive,ant,game⟩
    next h' => exact False.elim (Bool.noConfusion h)
  · rintro ⟨r,a,hr,ap,ant,game⟩
    refine ⟨r,?_⟩
    rw [if_pos hr]
    simpa only [holds_exOn,holds,positive_vector_formula_holds,antitone_formula_holds,direct_trial_formula_holds,
      value_varA,value_up] using (show ∃ b : Fin r.val→ℝ,(∀ i,0<b i) ∧ Antitone b ∧ directPolynomialTrial k b (t.value v) from ⟨a,ap,ant,game⟩)

theorem inverse_cut_formula_holds {V : Type} (k R : ℕ) (v : V→ℝ) (t : NamedIntegerTerm V) :
    holds v (inverseCutFormula k R t) ↔ ∃ (r : Fin (R+1)) (a : Fin r.val→ℝ),(∀ i,0<a i) ∧ inversePolynomialTrial k a (t.value v) := by
  simp only [inverseCutFormula,holds_anyFin,holds_exOn,holds,positive_vector_formula_holds,
    inverse_trial_formula_holds,value_varA,value_up]

end VolumePaper.FixedEnd

