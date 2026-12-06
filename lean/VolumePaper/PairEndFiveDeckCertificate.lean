import VolumePaper.PairEndRationalTemplate
import VolumePaper.PairEndFiveTailMean

namespace VolumePaper.PairEnd.FiveDeck
open Finset VolumePaper.Model
open scoped BigOperators

structure Box where
  b0 : ℚ
  b1 : ℚ
  h0 : ℚ
  h1 : ℚ
  a0 : ℚ
  j0 : ℚ
  f0 : ℚ
  deriving Repr

def lower (B : Box) : Fin 5→ℚ := ![B.b0/B.h1,B.b0,B.a0,B.j0,B.f0]

def normalizer (B : Box) : ℚ :=
  let a := max (max B.a0 B.j0) (1/3)
  let b := max B.j0 ((1-a)/2)
  let c := 1-a-b
  let u := a*b+a*c+b*c
  let v := a*b*c
  3*(B.b1*(B.b1+u)+B.h0*(B.b1*u+v))/(B.b1*(B.b1+1)+B.h0*(B.b1+u))

def fits (B : Box) (v : Fin 5→ℝ) : Prop :=
  (B.b0:ℝ)≤v 1 ∧ v 1≤(B.b1:ℝ) ∧
  (B.h0:ℝ)≤v 1/v 0 ∧ v 1/v 0≤(B.h1:ℝ) ∧
  (B.a0:ℝ)≤v 2 ∧ (B.j0:ℝ)≤v 3 ∧ (B.f0:ℝ)≤v 4

def accept (B : Box) (q : ℚ) (deck : List (Fin 5→ℤ)) : Bool :=
  decide (0≤B.b0 ∧ 0≤B.h0 ∧ 0<B.h1 ∧ 0≤B.a0 ∧ 0≤B.j0 ∧ 0≤B.f0) &&
  deck.all (fun w => decide (∃i,w i≠0)) &&
  decide (∀ i j : Fin 5,i≠j →
    0<rationalTemplateDen deck (lower B) i j ∧
    q*normalizer B*rationalTemplateDen deck (lower B) i j≤
      rationalTemplateNum deck (lower B) i j)

theorem lower_corner (B : Box) (v : Fin 5→ℝ) (vp : ∀i,0<v i) (h : fits B v)
    (b0 : 0≤B.b0) (h1 : 0<B.h1) :
    ∀ i,((lower B i):ℝ)≤v i := by
  have H : 0<(B.h1:ℝ) := by exact_mod_cast h1
  intro i
  fin_cases i
  · change ((B.b0/B.h1:ℚ):ℝ)≤v 0
    rw [Rat.cast_div,div_le_iff₀ H]
    refine h.1.trans ?_
    have u := (div_le_iff₀ (vp 0)).mp h.2.2.2.1
    simpa only [mul_comm] using u
  · exact h.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.1
  · exact h.2.2.2.2.2.2

/-- Boolean exact tests for a single leaf of the five-row direct template
certificate imply the strict comparison for every physical spectrum
within that leaf. The strictness is supplied by the rational upper
isolant, so the rational determinant tests may use non-strict signs. -/
theorem accept_sound (B : Box) (q : ℚ) (deck : List (Fin 5→ℤ))
    (checks : accept B q deck=true) (q0 : 0≤q) (target : ℝ) (below : target<(q:ℝ))
    (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : v 2+v 3+v 4=1) (h : fits B v) : target<rho v 2 := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at checks
  obtain ⟨⟨⟨b0,h0,h1,a0,j0,f0⟩,valid⟩,templateTests⟩ := checks
  have lc : ∀ i,0≤lower B i := by
    intro i
    fin_cases i
    · exact div_nonneg b0 h1.le
    · exact b0
    · exact a0
    · exact j0
    · exact f0
  have xwrap := rational_template_minimax_lower (by decide : 2≤5) deck valid
    (lower B) lc v vp (lower_corner B v vp h b0 h1) (q*normalizer B) templateTests
  have q0' : (0:ℝ)≤q := by exact_mod_cast q0
  have mean : y v 2≤(normalizer B:ℝ) := by
    have h0' : (0:ℝ)≤B.h0 := by exact_mod_cast h0
    have H := fiveMean_box_bound v vp ord mass h.2.1 h0' h.2.2.1
      h.2.2.2.2.1 h.2.2.2.2.2.1
    simpa only [normalizer,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_max,
      Rat.cast_ofNat,Rat.cast_one,exactPairMeanQuot,threeTailU,threeTailV,mul_div_assoc] using H
  have yp : 0<y v 2 := universal_y_positive (by decide) v vp
  change target<x v 2/y v 2
  apply (lt_div_iff₀ yp).mpr
  have x0 : (q:ℝ)*(normalizer B:ℝ)≤x v 2 := by exact_mod_cast xwrap
  exact ((mul_lt_mul_of_pos_right below yp).trans_le
    (mul_le_mul_of_nonneg_left mean q0')).trans_le x0

#print axioms accept_sound
end VolumePaper.PairEnd.FiveDeck
