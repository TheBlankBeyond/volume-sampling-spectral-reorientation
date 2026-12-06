import VolumePaper.PairEndFiveSpectralBox

namespace VolumePaper.PairEnd.FiveSpectral
open Finset VolumePaper.Model
open scoped BigOperators

inductive Coordinate | b | h | a | j | f

def axis (B : Box) : Coordinate→Interval
  | .b => B.b | .h => B.h | .a => B.a | .j => B.j | .f => B.f

def replace (B : Box) : Coordinate→Interval→Box
  | .b => fun v => {B with b:=v}
  | .h => fun v => {B with h:=v}
  | .a => fun v => {B with a:=v}
  | .j => fun v => {B with j:=v}
  | .f => fun v => {B with f:=v}

noncomputable def value (v : Fin 5→ℝ) : Coordinate→ℝ
  | .b => v 1 | .h => v 1/v 0 | .a => v 2 | .j => v 3 | .f => v 4

theorem fits_iff (B : Box) (v : Fin 5→ℝ) :
    fits B v ↔ ∀ i,holds (axis B i) (value v i) := by
  constructor
  · intro h i
    cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2.1
    · exact h.2.2.2.2
  · intro h
    exact ⟨h .b,h .h,h .a,h .j,h .f⟩

def mid (I : Interval) : ℤ := (I.lo+I.hi)/2

def left (B : Box) (i : Coordinate) : Box :=
  replace B i ⟨(axis B i).lo,mid (axis B i)⟩

def right (B : Box) (i : Coordinate) : Box :=
  replace B i ⟨mid (axis B i),(axis B i).hi⟩

theorem split_covers (B : Box) (i : Coordinate) (v : Fin 5→ℝ) (f : fits B v) :
    fits (left B i) v ∨ fits (right B i) v := by
  have H := (fits_iff B v).mp f
  rcases le_total ((S:ℝ)*value v i) (mid (axis B i):ℝ) with hl|hr
  · left
    apply (fits_iff _ _).mpr
    intro u
    by_cases e : i=u
    · subst u
      have eq : axis (left B i) i=⟨(axis B i).lo,mid (axis B i)⟩ := by cases i <;> rfl
      rw [eq]
      exact ⟨(H _).1,hl⟩
    · have eq : axis (left B i) u=axis B u := by
        cases i <;> cases u <;> first | contradiction | rfl
      rw [eq]
      exact H u
  · right
    apply (fits_iff _ _).mpr
    intro u
    by_cases e : i=u
    · subst u
      have eq : axis (right B i) i=⟨mid (axis B i),(axis B i).hi⟩ := by cases i <;> rfl
      rw [eq]
      exact ⟨hr,(H _).2⟩
    · have eq : axis (right B i) u=axis B u := by
        cases i <;> cases u <;> first | contradiction | rfl
      rw [eq]
      exact H u

def infeasible (B : Box) : Bool :=
  decide (B.a.hi<B.a.lo ∨ B.j.hi<B.j.lo ∨ B.f.hi<B.f.lo)

theorem no_fit {B : Box} (check : infeasible B=true) {v : Fin 5→ℝ} (h : fits B v) : False := by
  rcases (of_decide_eq_true check) with ha|hj|hf
  · have z := h.2.2.1.1.trans h.2.2.1.2
    exact (not_lt_of_ge z) (by exact_mod_cast ha)
  · have z := h.2.2.2.1.1.trans h.2.2.2.1.2
    exact (not_lt_of_ge z) (by exact_mod_cast hj)
  · have z := h.2.2.2.2.1.trans h.2.2.2.2.2
    exact (not_lt_of_ge z) (by exact_mod_cast hf)

inductive Tree (mark : Type)
  | empty
  | template (i : ℕ)
  | analytic (third : Bool) (m : mark)
  | binary (i : Coordinate) (l r : Tree mark)

def check {mark : Type} (dec : Box→Bool→mark→Bool)
    (decks : ℕ→List (Fin 5→ℤ)) (q : ℚ) (B : Box) : Tree mark→Bool
  | .empty => infeasible (clip B)
  | .template i => FiveDeck.accept (deckBox (clip B)) q (decks i)
  | .analytic third m => dec (clip B) third m
  | .binary i l r => check dec decks q (left (clip B) i) l &&
      check dec decks q (right (clip B) i) r

theorem tree_sound {mark : Type} (dec : Box→Bool→mark→Bool)
    (decks : ℕ→List (Fin 5→ℤ)) (q : ℚ) (q0 : 0≤q) (goal : ℝ) (hq : goal<(q:ℝ))
    (sound : ∀ B third m v,dec B third m=true → (∀i,0<v i) → Antitone v →
      v 2+v 3+v 4=1 → fits B v → goal<rho v 2)
    (T : Tree mark) (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : v 2+v 3+v 4=1)
    (B : Box) (fitsB : fits B v) (pass : check dec decks q B T=true) :
    goal<rho v 2 := by
  induction T generalizing B with
  | empty =>
    exact (no_fit pass (clip_preserves_actual B v ord mass fitsB)).elim
  | template i =>
    exact FiveDeck.accept_sound _ q (decks i) pass q0 goal hq v vp ord mass
      (deck_fits _ v (clip_preserves_actual B v ord mass fitsB))
  | analytic t m =>
    exact sound _ t m v pass vp ord mass (clip_preserves_actual B v ord mass fitsB)
  | binary i l r hl hr =>
    obtain ⟨pl,pr⟩ := Bool.and_eq_true_iff.mp pass
    rcases split_covers (clip B) i v (clip_preserves_actual B v ord mass fitsB) with h|h
    · exact hl _ h pl
    · exact hr _ h pr

#print axioms tree_sound
end VolumePaper.PairEnd.FiveSpectral
