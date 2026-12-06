import VolumePaper.FixedEndFormulaFinite
import VolumePaper.FixedEndEffectiveFinitePrefix

namespace VolumePaper.FixedEnd
open Finset Matrix VolumePaper.Model VolumePaper.Ridge NamedIntegerTerm NamedRealFormula
open scoped BigOperators

def chartMonomialTerm {V : Type} {n : ℕ} (H B : Finset (Fin n)) (w : Fin n→NamedIntegerTerm V) : NamedIntegerTerm V :=
  NamedIntegerTerm.prod n (fun i => if i∈H then (if i∈B then .c 1 else w i) else (if i∈B then w i else .c 1))

theorem chart_monomial_term_value {V : Type} {n : ℕ} (v : V→ℝ) (H B : Finset (Fin n)) (w : Fin n→NamedIntegerTerm V) :
    (chartMonomialTerm H B w).value v=chartMonomial H B (fun i => (w i).value v) := by
  rw [chartMonomialTerm,value_prod,chartMonomial]
  apply prod_congr rfl
  intro i _
  by_cases h : i∈H <;> by_cases b : i∈B <;> simp [h,b,value]

def chartCoefficientTerm {V : Type} {n : ℕ} (H : Finset (Fin n)) (w : Fin n→NamedIntegerTerm V) (j : ℕ) : NamedIntegerTerm V :=
  sumType (↑((univ : Finset (Fin n)).powersetCard j)) (fun B => chartMonomialTerm H B.val w)

theorem chart_coefficient_term_value {V : Type} {n : ℕ} (v : V→ℝ) (H : Finset (Fin n)) (w : Fin n→NamedIntegerTerm V) (j : ℕ) :
    (chartCoefficientTerm H w j).value v=chartCoefficient H (fun i => (w i).value v) j := by
  rw [chartCoefficientTerm,value_sumType,chartCoefficient]
  simp only [chart_monomial_term_value]
  exact Finset.sum_coe_sort ((univ : Finset (Fin n)).powersetCard j) (fun B => chartMonomial H B (fun i => (w i).value v))

def selectedGramTerm {V : Type} {n : ℕ} (I : Finset (Fin n))
    (O : Matrix (Fin n) (Fin n) (NamedIntegerTerm V)) : Matrix (Fin n) (Fin n) (NamedIntegerTerm V) :=
  fun i j => sumType I (fun l => .mul (O l.val i) (O l.val j))

def subsetMinorTerm {V : Type} {n : ℕ} (I : Finset (Fin n))
    (A : Matrix (Fin n) (Fin n) (NamedIntegerTerm V)) : NamedIntegerTerm V :=
  let e : I≃Fin (Fintype.card I) := Encodable.fintypeEquivFin
  determinant (Fintype.card I) (fun i j => A (e.symm i).val (e.symm j).val)

theorem subset_minor_term_value {V : Type} {n : ℕ} (v : V→ℝ) (I : Finset (Fin n))
    (A : Matrix (Fin n) (Fin n) (NamedIntegerTerm V)) :
    (subsetMinorTerm I A).value v=minor (A.map (value v)) I := by
  let e : I≃Fin (Fintype.card I) := Encodable.fintypeEquivFin
  rw [subsetMinorTerm,value_determinant]
  exact Matrix.det_submatrix_equiv_self e.symm ((A.map (value v)).submatrix (fun i : I => i.val) (fun i : I => i.val))

def chartPrincipalTerm {V : Type} {n : ℕ} (H I : Finset (Fin n)) (w : Fin n→NamedIntegerTerm V)
    (O : Matrix (Fin n) (Fin n) (NamedIntegerTerm V)) : NamedIntegerTerm V :=
  sumType (↑((univ : Finset (Fin n)).powersetCard I.card)) (fun B => .mul
    (chartMonomialTerm H B.val w) (subsetMinorTerm B.val (selectedGramTerm I O)))

theorem chart_principal_term_value {V : Type} {n : ℕ} (v : V→ℝ) (H I : Finset (Fin n)) (w : Fin n→NamedIntegerTerm V)
    (O : Matrix (Fin n) (Fin n) (NamedIntegerTerm V)) :
    (chartPrincipalTerm H I w O).value v=chartPrincipal H I (fun i => (w i).value v) (O.map (value v)) := by
  let U := (O.map (value v))ᵀ.submatrix id (fun j : I => j.val)
  have g : (selectedGramTerm I O).map (value v)=U*Uᵀ := by
    ext i j
    simp [selectedGramTerm,Matrix.map_apply,value_sumType,value,Matrix.mul_apply,U,Matrix.submatrix_apply]
  rw [chartPrincipalTerm,value_sumType,chartPrincipal]
  simp only [value,chart_monomial_term_value,subset_minor_term_value,g]
  exact Finset.sum_coe_sort ((univ : Finset (Fin n)).powersetCard I.card) (fun B => chartMonomial H B (fun i => (w i).value v)*minor (U*Uᵀ) B)

def chartExtensionsTerm {V : Type} {n : ℕ} (H I : Finset (Fin n)) (w : Fin n→NamedIntegerTerm V)
    (O : Matrix (Fin n) (Fin n) (NamedIntegerTerm V)) : NamedIntegerTerm V :=
  sumType (↑Iᶜ : Type) (fun j => chartPrincipalTerm H (insert j.val I) w O)

theorem chart_extensions_term_value {V : Type} {n : ℕ} (v : V→ℝ) (H I : Finset (Fin n)) (w : Fin n→NamedIntegerTerm V)
    (O : Matrix (Fin n) (Fin n) (NamedIntegerTerm V)) :
    (chartExtensionsTerm H I w O).value v=chartExtensionSum H I (fun i => (w i).value v) (O.map (value v)) := by
  rw [chartExtensionsTerm,value_sumType,chartExtensionSum]
  simp only [chart_principal_term_value]
  exact Finset.sum_coe_sort Iᶜ (fun j => chartPrincipal H (insert j I) (fun i => (w i).value v) (O.map (value v)))

def orthogonalFormula {V : Type} {n : ℕ} (O : Matrix (Fin n) (Fin n) (NamedIntegerTerm V)) : NamedRealFormula V :=
  allFin n (fun i => allFin n (fun j => equal
    (sum n (fun l => .mul (O l i) (O l j))) (.c (if i=j then 1 else 0))))

theorem orthogonal_formula_holds {V : Type} {n : ℕ} (v : V→ℝ)
    (O : Matrix (Fin n) (Fin n) (NamedIntegerTerm V)) :
    holds v (orthogonalFormula O) ↔ Orthogonal (O.map (value v)) := by
  simp only [orthogonalFormula,holds_allFin,holds_equal,value_sum,value]
  constructor
  · intro h
    change _=1
    ext i j
    simpa [Matrix.mul_apply,Matrix.map_apply,Matrix.one_apply] using h i j
  · intro h i j
    have e := congrFun (congrFun (show (O.map (value v))ᵀ*O.map (value v)=1 from h) i) j
    simpa [Matrix.mul_apply,Matrix.map_apply,Matrix.one_apply] using e

def chartSuperlevelFormula {V : Type} {n : ℕ} (H : Finset (Fin n)) (w : Fin n→NamedIntegerTerm V)
    (c : NamedIntegerTerm V) : NamedRealFormula V :=
  exOn (Fin n×Fin n) (
    let O : Matrix (Fin n) (Fin n) (NamedIntegerTerm ((Fin n×Fin n)⊕V)) := fun i j => varA (i,j)
    let a := fun i => (w i).up
    .both (orthogonalFormula O) (allType (Finset (Fin n)) (fun I =>
      if I.card=H.card then le
        (.mul (.mul (.mul c.up (.c ((H.card:ℤ)+1))) (chartCoefficientTerm H a (H.card+1))) (chartPrincipalTerm H I a O))
        (.mul (chartCoefficientTerm H a H.card) (chartExtensionsTerm H I a O)) else .truth true)))

theorem chart_superlevel_formula_holds {V : Type} {n : ℕ} (v : V→ℝ) (H : Finset (Fin n))
    (w : Fin n→NamedIntegerTerm V) (c : NamedIntegerTerm V) :
    holds v (chartSuperlevelFormula H w c) ↔ finitePhysicalSuperlevel H (fun i => (w i).value v) (c.value v) := by
  rw [finite_physical_superlevel_iff]
  simp only [chartSuperlevelFormula,holds_exOn,holds,orthogonal_formula_holds,holds_allType]
  have block (O : Fin n×Fin n→ℝ) :
      Matrix.map (fun i j : Fin n => varA (V:=V) (i,j)) (value (Sum.elim O v))=fun i j => O (i,j) := rfl
  constructor
  · rintro ⟨m,hm,all⟩
    refine ⟨fun i j => m (i,j),hm,?_⟩
    intro I card
    have h := all I
    rw [if_pos card] at h
    simpa only [holds_le,value,chart_coefficient_term_value,chart_principal_term_value,chart_extensions_term_value,
      value_up,Int.cast_add,Int.cast_one,Int.cast_natCast,block] using h
  · rintro ⟨O,ho,h⟩
    refine ⟨fun x => O x.1 x.2,ho,fun I => ?_⟩
    by_cases card : I.card=H.card
    · rw [if_pos card]
      simpa only [holds_le,value,chart_coefficient_term_value,chart_principal_term_value,chart_extensions_term_value,
        value_up,Int.cast_add,Int.cast_one,Int.cast_natCast,block] using h I card
    · rw [if_neg card]
      rfl

def finitePhysicalUpperFormula {V : Type} {n k : ℕ} (hk : k<n) (c : NamedIntegerTerm V) : NamedRealFormula V :=
  exOn (Fin n) (.both (allFin n (fun i => less (.c 0) (varA i)))
    (.neg (chartSuperlevelFormula (matchedPositions (Fin.castLEEmb hk.le)) varA c.up)))

theorem finite_physical_upper_formula_holds {V : Type} {n k : ℕ} (hk : k<n) (v : V→ℝ) (c : NamedIntegerTerm V) :
    holds v (finitePhysicalUpperFormula hk c) ↔ C n k<c.value v := by
  rw [(finite_physical_polynomial_cuts hk (c.value v)).1]
  simp only [finitePhysicalUpperFormula,holds_exOn,holds,holds_allFin,holds_less,value,Int.cast_zero,
    value_varA,chart_superlevel_formula_holds,value_up]

end VolumePaper.FixedEnd

