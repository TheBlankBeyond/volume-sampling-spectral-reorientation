import VolumePaper.PairEndRationalReflection
import VolumePaper.PairEndTwoRowLowerCorner
import VolumePaper.UniversalInfimum

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical

def integerTemplateWeight {n : ℕ} (deck : List (Fin n→ℤ)) (i j a b : Fin n) : ℤ :=
  let H := integerReflectionProduct deck
  (H i a*H j b-H i b*H j a)^2

def rationalTemplateDen {n : ℕ} (deck : List (Fin n→ℤ)) (v : Fin n→ℚ) (i j : Fin n) : ℚ :=
  ∑a,∑b,v a*v b*(integerTemplateWeight deck i j a b:ℚ)

def rationalTemplateNum {n : ℕ} (deck : List (Fin n→ℤ)) (v : Fin n→ℚ) (i j : Fin n) : ℚ :=
  ∑a,∑b,v a*v b*(integerTemplateWeight deck i j a b:ℚ)*((∑q,v q)-v a-v b)

theorem template_weight_physical {n : ℕ} (deck : List (Fin n→ℤ))
    (valid : ∀w∈deck,∃i,w i≠0) (i j a b : Fin n) :
    pairWeight (reflectedOrientation deck i) (reflectedOrientation deck j) a b =
      (integerTemplateWeight deck i j a b:ℝ)/(reflectionProductScale deck:ℝ)^4 := by
  let s : ℝ := reflectionProductScale deck
  have sp : 0<s := by dsimp [s]; exact_mod_cast reflection_product_scale_pos deck valid
  simp only [pairWeight,reflectedOrientation,integerTemplateWeight,Int.cast_pow,Int.cast_sub,Int.cast_mul]
  dsimp [s] at sp
  field_simp [sp.ne']
  <;> ring

private theorem reflection_sum_div {a : Type*} [Fintype a] (f : a→ℝ) (s : ℝ) :
    (∑i,f i/s)=(∑i,f i)/s := by simp only [div_eq_mul_inv,sum_mul]

theorem rational_template_physical_lower {n : ℕ} (deck : List (Fin n→ℤ))
    (valid : ∀w∈deck,∃i,w i≠0) (l : Fin n→ℚ) (lp : ∀i,0≤l i)
    (w : Fin n→ℝ) (wp : ∀ i,0<w i) (compare : ∀ i,(l i:ℝ)≤w i)
    {i j : Fin n} (ne : i≠j) (hd : 0<rationalTemplateDen deck l i j) (c : ℚ)
    (sign : c*rationalTemplateDen deck l i j≤rationalTemplateNum deck l i j) :
    (c:ℝ)≤residual (orientation w (reflectedOrientation deck)) {i,j} := by
  let O := reflectedOrientation deck
  let s : ℝ := reflectionProductScale deck
  have sp : 0<s := by dsimp [s]; exact_mod_cast reflection_product_scale_pos deck valid
  let v (i : Fin n) : ℝ := l i
  have den : (∑a,∑b,v a*v b*pairWeight (O i) (O j) a b)=
      (rationalTemplateDen deck l i j:ℝ)/s^4 := by
    unfold rationalTemplateDen
    push_cast
    rw [←reflection_sum_div]
    apply sum_congr rfl
    intro a _
    rw [←reflection_sum_div]
    apply sum_congr rfl
    intro b _
    rw [show pairWeight (O i) (O j) a b=(integerTemplateWeight deck i j a b:ℝ)/s^4
      from template_weight_physical deck valid i j a b]
    change v a*v b*((integerTemplateWeight deck i j a b:ℝ)/s^4)=
      (v a*v b*(integerTemplateWeight deck i j a b:ℝ))/s^4
    ring
  have num : (∑a,∑b,v a*v b*pairWeight (O i) (O j) a b*((∑q,v q)-v a-v b))=
      (rationalTemplateNum deck l i j:ℝ)/s^4 := by
    unfold rationalTemplateNum
    push_cast
    rw [←reflection_sum_div]
    apply sum_congr rfl
    intro a _
    rw [←reflection_sum_div]
    apply sum_congr rfl
    intro b _
    rw [show pairWeight (O i) (O j) a b=(integerTemplateWeight deck i j a b:ℝ)/s^4
      from template_weight_physical deck valid i j a b]
    change _=(v a*v b*(integerTemplateWeight deck i j a b:ℝ)*((∑q,v q)-v a-v b))/s^4
    ring
  have hp : 0<(rationalTemplateDen deck l i j:ℝ) := by exact_mod_cast hd
  have dp : 0<∑a,∑b,v a*v b*pairWeight (O i) (O j) a b := by rw [den]; positivity
  have H := pair_residual_lower_corner O (reflected_orientation_orthogonal deck valid) ne
    v w (fun i => Rat.cast_nonneg.mpr (lp i)) wp compare dp
  have H' : (c:ℝ)≤pairQuotient O i j v := by
    unfold pairQuotient
    dsimp only
    rw [num,den,div_div_div_cancel_right₀ (pow_ne_zero _ sp.ne')]
    exact (le_div_iff₀ hp).mpr (by exact_mod_cast sign)
  exact H'.trans H

#print axioms rational_template_physical_lower

/-- A single exact integer deck protects every actual row pair.
This turns a finite sign test at the given corner into the physical
maximin lower comparison. -/
theorem rational_template_minimax_lower {n : ℕ} (hn : 2≤n)
    (deck : List (Fin n→ℤ)) (valid : ∀w∈deck,∃i,w i≠0)
    (l : Fin n→ℚ) (lp : ∀i,0≤l i) (w : Fin n→ℝ) (wp : ∀ i,0<w i)
    (compare : ∀i,(l i:ℝ)≤w i) (c : ℚ) (tests : ∀ i j : Fin n, i≠j →
      0<rationalTemplateDen deck l i j ∧ c*rationalTemplateDen deck l i j≤rationalTemplateNum deck l i j) :
    (c:ℝ)≤x w 2 := by
  apply x_lower_of_orientation hn w wp (reflectedOrientation deck) (reflected_orientation_orthogonal deck valid)
  intro I hI
  obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp hI
  exact rational_template_physical_lower deck valid l lp w wp compare ne (tests i j ne).1 c (tests i j ne).2

#print axioms rational_template_minimax_lower
end VolumePaper.PairEnd
