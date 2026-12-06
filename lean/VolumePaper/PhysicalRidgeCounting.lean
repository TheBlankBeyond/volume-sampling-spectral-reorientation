import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace VolumePaper.Ridge
open Finset Polynomial
noncomputable section

/-- Each extension by one label occurs exactly once. -/
private theorem supersets_by_one {n d : ℕ} (S : Finset (Fin n)) (hs : S.card + 1 = d) :
    ((univ : Finset (Finset (Fin n))).filter fun B => B.card = d).filter (S ⊆ ·) =
      Sᶜ.image (fun i => insert i S) := by
  classical
  ext B
  simp only [mem_filter, mem_univ, true_and, mem_image, mem_compl]
  constructor
  · rintro ⟨hB,hsub⟩
    have one : (B \ S).card = 1 := by rw [card_sdiff_of_subset hsub]; omega
    obtain ⟨i, hi⟩ := card_eq_one.mp one
    have hmem : i ∈ B \ S := by simp [hi]
    refine ⟨i, (mem_sdiff.mp hmem).2, ?_⟩
    rw [← singleton_union, ← hi, sdiff_union_of_subset hsub]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨by rw [card_insert_of_notMem hi, hs], subset_insert _ _⟩

theorem extension_sum {n d : ℕ} (S : Finset (Fin n)) (hs : S.card + 1 = d)
    (w : Fin n → ℝ) :
    (∑ B : Finset (Fin n) with B.card = d, if S ⊆ B then ∏ i ∈ B, w i else 0) =
    (∏ i ∈ S, w i) * ∑ i ∈ Sᶜ, w i := by
  classical
  rw [← sum_filter, supersets_by_one S hs, sum_image S.insert_inj_on', mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [prod_insert (mem_compl.mp hi), mul_comm]

def rowWeight {n : ℕ} (J : Finset (Fin n)) (i : Fin n) : ℝ[X] :=
  X + Polynomial.C (if i ∈ J then 1 else 0)

/-- For a selected label, its weight plus the scaled logarithmic derivative
of that weight is always 1 + 2t. This is a division-free identity. -/
theorem prod_weight_balance {n : ℕ} (J S : Finset (Fin n)) (t : ℝ) :
    let q := ∏ i ∈ S, rowWeight J i
    t*(1+t)*q.derivative.eval t + q.eval t * (∑ i ∈ S, (rowWeight J i).eval t) =
      (S.card : ℝ)*(1+2*t)*q.eval t := by
  classical
  dsimp only
  simp only [derivative_prod_finset, eval_finsetSum, rowWeight, derivative_add,
    derivative_X, derivative_C, add_zero, mul_one, eval_prod, eval_add, eval_X, eval_C]
  let w (i : Fin n) := t + if i ∈ J then (1 : ℝ) else 0
  change t*(1+t)*(∑ i ∈ S, ∏ k ∈ S.erase i, w k) + (∏ k ∈ S, w k) * (∑ i ∈ S, w i) =
    S.card * (1+2*t) * ∏ k ∈ S, w k
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_assoc]
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro i hi
  rw [← prod_erase_mul S w hi]
  by_cases h : i ∈ J <;> simp [w, h] <;> ring

theorem total_weight {n : ℕ} (J : Finset (Fin n)) (t : ℝ) :
    ∑ i, (rowWeight J i).eval t = (n : ℝ)*t + J.card := by
  simp only [rowWeight, eval_add, eval_X, eval_C, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_boole, filter_mem_eq_inter, univ_inter]

end
end VolumePaper.Ridge
