import VolumePaper.MatchedRayAssembly
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Polynomial.Splits

namespace VolumePaper.MatchedRay
open Polynomial Filter Set
open scoped Topology

private theorem splits_deriv {P : ℝ[X]} (h : P.Splits) : P.derivative.Splits := by
  rw [splits_iff_card_roots] at h ⊢
  have H := P.card_roots_le_derivative
  have H' := P.derivative.card_roots'
  have H'' := natDegree_derivative_le P
  omega

theorem matched_mean_splits (k d : ℕ) : (meanPolynomial k d).Splits := by
  have full : (fullPolynomial k d).Splits := by
    unfold fullPolynomial
    exact (Splits.X.pow k).mul ((Splits.X_add_C 1).pow d)
  have iter (i : ℕ) : (derivative^[i] (fullPolynomial k d)).Splits := by
    induction i with
    | zero => exact full
    | succ i ih => rw [Function.iterate_succ_apply']; exact splits_deriv ih
  have h : C (k.factorial : ℝ) * meanPolynomial k d =
      derivative^[k] (fullPolynomial k d) := by
    rw [← Polynomial.smul_eq_C_mul]
    simpa [meanPolynomial, Nat.cast_smul_eq_nsmul] using
      congrFun (factorial_smul_hasseDeriv (R := ℝ) (k := k)) (fullPolynomial k d)
  have hh := iter k
  rw [← h, splits_mul_iff (C_ne_zero.mpr (by exact_mod_cast Nat.factorial_ne_zero k))] at hh
  · exact hh.2
  · exact fun H => (mean_positive (k := k) (d := d) zero_lt_one).ne' (by rw [H, eval_zero])

private theorem resolvents_derivative (m : Multiset ℝ) {t : ℝ} (ht : 0 < t)
    (hm : ∀ z ∈ m, z ≤ 0) :
    HasDerivAt (fun s => (m.map fun z => 1/(s-z)).sum)
      ((m.map fun z => -((1/(t-z))^2)).sum) t := by
  induction m using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const t (0:ℝ)
  | cons z m ih =>
    have hz := hm z (Multiset.mem_cons_self _ _)
    have hne : t-z ≠ 0 := by linarith
    have hterm : HasDerivAt (fun s : ℝ => 1/(s-z)) (-((1/(t-z))^2)) t := by
      convert ((hasDerivAt_id t).sub_const z).inv hne using 1 <;>
        simp [div_eq_mul_inv, inv_pow]
      rfl
    simpa only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply] using
      hterm.add (ih (fun x hx => hm x (Multiset.mem_cons_of_mem hx)))

theorem matched_mean_log_curvature (k d : ℕ) {t : ℝ} (ht : 0 < t) :
    let Z := meanPolynomial k d
    let Y := Z.derivative.eval t / Z.eval t
    Y^2 - Y/t ≤ Z.derivative.derivative.eval t / Z.eval t ∧
      Z.derivative.derivative.eval t / Z.eval t ≤ Y^2 := by
  let Z := meanPolynomial k d
  let r (s : ℝ) := (Z.roots.map fun z => 1/(s-z)).sum
  let E := (Z.roots.map fun z => (1/(t-z))^2).sum
  have hpos {s : ℝ} (hs : 0 < s) : 0 < Z.eval s := mean_positive hs
  have hnot : ∀ z ∈ Z.roots, z ≤ 0 := by
    intro z hz
    by_contra! hp
    have H := (isRoot_of_mem_roots hz : Z.IsRoot z)
    exact (hpos hp).ne' H
  have hR {s : ℝ} (hs : 0 < s) : Z.derivative.eval s / Z.eval s = r s :=
    (matched_mean_splits k d).eval_derivative_div_eval_of_ne_zero (hpos hs).ne'
  have hP {s : ℝ} (hs : 0 < s) : Z.derivative.eval s = Z.eval s * r s :=
    ((div_eq_iff (hpos hs).ne').mp (hR hs)).trans (mul_comm _ _)
  have hdr : HasDerivAt r (-E) t := by
    simpa [r, E, Multiset.sum_map_neg] using resolvents_derivative Z.roots ht hnot
  have h := ((Z.hasDerivAt t).mul hdr).congr_of_eventuallyEq
    (f₁ := fun s => Z.derivative.eval s) (by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hP hs)
  have heq : Z.derivative.derivative.eval t / Z.eval t = r t^2-E := by
    rw [← Z.derivative.deriv, h.deriv, hP ht]
    exact (div_eq_iff (hpos ht).ne').mpr (by ring)
  have he : E ≤ r t / t := by
    rw [div_eq_mul_inv, mul_comm]
    change (Z.roots.map (fun z => (1/(t-z))^2)).sum ≤
      t⁻¹ * (Z.roots.map (fun z => 1/(t-z))).sum
    rw [← Multiset.sum_map_mul_left]
    generalize hm : Z.roots = m at *
    clear hm
    induction m using Multiset.induction_on with
    | empty => simp
    | cons z m ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      apply add_le_add _ (ih (fun x hx => hnot x (Multiset.mem_cons_of_mem hx)))
      have hz := hnot z (Multiset.mem_cons_self _ _)
      have hh : 0 < t - z := by linarith only [ht,hz]
      have hi : (t-z)⁻¹ ≤ t⁻¹ := inv_anti₀ ht (by linarith only [hz])
      rw [one_div, pow_two]
      exact mul_le_mul_of_nonneg_right hi (inv_nonneg.mpr hh.le)
  have hE : 0 ≤ E := by
    dsimp [E]
    exact Multiset.sum_nonneg (by intro x hx; obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp hx; exact sq_nonneg _)
  dsimp only
  rw [hR ht, heq]
  constructor <;> linarith

end VolumePaper.MatchedRay
