import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Integer degrees make out-of-support coefficients zero at either end.
   The recursion is multiplication of the generating function by (1+a*z). -/
namespace VolumeGeneral

noncomputable def esp : List ℝ → ℤ → ℝ
  | [], i => if i = 0 then 1 else 0
  | a :: w, i => esp w i + a * esp w (i-1)

theorem esp_cross (w : List ℝ) (hw : ∀ a ∈ w, 0 ≤ a) (i j : ℤ) (h : i ≤ j) :
    esp w (i-1) * esp w (j+1) ≤ esp w i * esp w j := by
  induction w generalizing i j with
  | nil =>
    simp only [esp]
    split_ifs <;> norm_num <;> omega
  | cons a w ih =>
    have ha : 0 ≤ a := hw a (by simp)
    have ht : ∀ b ∈ w, 0 ≤ b := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    have h0 := ih ht i j h
    have h1 := ih ht (i-1) j (by omega)
    have h2 := ih ht (i-1) (j-1) (by omega)
    have h3 : esp w (i-1) * esp w j ≤ esp w i * esp w (j-1) := by
      by_cases he : i = j
      · subst j; exact le_of_eq (mul_comm _ _)
      · simpa using ih ht i (j-1) (by omega)
    simp only [esp]
    simp at h2 ⊢
    nlinarith [mul_nonneg ha (sub_nonneg.mpr (h1.trans h3)),
      mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h2)]

/-- Deleting arbitrary head coordinates lowers the coefficient degree by
    their count and increases the adjacent coefficient quotient. Cross
    multiplication covers zero coefficients and arbitrary zero entries. -/
theorem deletion (head tail : List ℝ) (hh : ∀ a ∈ head, 0 ≤ a)
    (ht : ∀ a ∈ tail, 0 ≤ a) (s r : ℤ) (hr : s + head.length ≤ r) :
    esp (head ++ tail) (r+1) * esp tail s ≤
      esp (head ++ tail) r * esp tail (s+1) := by
  induction head generalizing r with
  | nil =>
    simp only [List.nil_append]
    by_cases he : r = s
    · subst r; exact le_of_eq (mul_comm _ _)
    · have hs : s+1 ≤ r := by simp at hr; omega
      have H := esp_cross tail ht (s+1) r hs
      simpa [mul_comm] using H
  | cons a w ih =>
    have ha : 0 ≤ a := hh a (by simp)
    have hw : ∀ b ∈ w, 0 ≤ b := fun b hb => hh b (List.mem_cons_of_mem _ hb)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hr
    have H := ih hw r (by omega)
    have J := ih hw (r-1) (by omega)
    simp at J
    simp only [List.cons_append, esp, add_sub_cancel_right]
    nlinarith [mul_nonneg ha (sub_nonneg.mpr J)]

#print axioms deletion
end VolumeGeneral
