import VolumePaper.PhysicalRidgeTheorem
import VolumePaper.MatchedOrbit
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

namespace VolumePaper.Ridge
open VolumePaper.Model Matrix Finset Polynomial Filter Set
open scoped BigOperators Topology

theorem frameP_lower_curvature {n d : ℕ} (U : RMat n d) (J : Finset (Fin n))
    (hJ : J.card = d) (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    (frameP U J).derivative.derivative.eval t =
      (frameP U J).eval t *
        (ridgeCost U J t ^ 2 - ∑ i : J, ((t + (ProjectorLimit.gram_posSemidef U J).1.eigenvalues i)⁻¹)^2) := by
  let P := frameP U J
  let a (i : J) := (ProjectorLimit.gram_posSemidef U J).1.eigenvalues i
  let r (s : ℝ) := ∑ i, (s + a i)⁻¹
  have hld (s : ℝ) (hs : 0 < s) : P.derivative.eval s = P.eval s * r s := by
    have H := frameP_logDerivative U J hJ hd hs
    rw [ProjectorLimit.ridgeCost_eq U J hs] at H
    change P.derivative.eval s / P.eval s = r s at H
    have hp : 0 < P.eval s := by
      dsimp [P]
      rw [frameP_row U J hJ, pencilPoly_eval, add_comm]
      exact ((Matrix.PosDef.one.smul hs).add_posSemidef
        (ProjectorLimit.gram_posSemidef U J)).det_pos
    exact ((div_eq_iff hp.ne').mp H).trans (mul_comm _ _)
  have hd_r : HasDerivAt r (∑ i : J, -((t+a i)⁻¹)^2) t := by
    apply HasDerivAt.fun_sum
    intro i _
    have ha : t + a i ≠ 0 := (add_pos_of_pos_of_nonneg ht
      ((ProjectorLimit.gram_posSemidef U J).eigenvalues_nonneg i)).ne'
    convert ((hasDerivAt_id t).add_const (a i)).inv ha using 1 <;> simp [div_eq_mul_inv, inv_pow]
  have H := ((P.hasDerivAt t).mul hd_r).congr_of_eventuallyEq
    (f₁ := fun s => P.derivative.eval s) (by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hld s hs)
  rw [← P.derivative.deriv, H.deriv, hld t ht]
  have hrt : ridgeCost U J t = r t := ProjectorLimit.ridgeCost_eq U J ht
  rw [hrt]
  change _ = P.eval t * (r t ^ 2 - ∑ i : J, ((t+a i)⁻¹)^2)
  rw [Finset.sum_neg_distrib]
  ring

theorem basisCost_le_ridge_square {n d : ℕ} (U : RMat n d) (hU : Parseval U)
    (J : Finset (Fin n)) (hJ : J.card = d) (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    basisCost U ≤ (1+((n:ℝ)-2*d+2)*t) * ridgeCost U J t +
      t*(1+t)*ridgeCost U J t ^ 2 := by
  have hp : 0 < (frameP U J).eval t := by
    rw [frameP_row U J hJ, pencilPoly_eval, add_comm]
    exact ((Matrix.PosDef.one.smul ht).add_posSemidef
      (ProjectorLimit.gram_posSemidef U J)).det_pos
  have H := physical_ridge U hU J hJ hd t ht
  have H' : (frameP U J).derivative.eval t = (frameP U J).eval t * ridgeCost U J t :=
    ((div_eq_iff hp.ne').mp (frameP_logDerivative U J hJ hd ht)).trans (mul_comm _ _)
  rw [H', frameP_lower_curvature U J hJ hd ht] at H
  have hn : 0 ≤ t*(1+t) * (∑ i : J,
      ((t + (ProjectorLimit.gram_posSemidef U J).1.eigenvalues i)⁻¹)^2) :=
    mul_nonneg (by linarith only [ht, mul_pos ht ht])
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  by_contra! hcontra
  have hc := mul_lt_mul_of_pos_right hcontra hp
  have hE := mul_nonneg hp.le hn
  nlinarith only [H, hE, hc]

theorem ridgeMaximum_comparison {n d : ℕ} (hd : 0 < d) (h : 2*d ≤ n)
    {t : ℝ} (ht : 0 < t) :
    ridgeMaximum n d t ≤ B n d ∧
    B n d ≤ (1+((n:ℝ)-2*d+2)*t) * ridgeMaximum n d t +
      t*(1+t)*ridgeMaximum n d t ^ 2 := by
  let a := 1+((n:ℝ)-2*d+2)*t
  let c := t*(1+t)
  have ha : 0 ≤ a := by
    have H : 2 * (d:ℝ) ≤ n := by exact_mod_cast h
    have H' : 0 ≤ (n:ℝ)-2*d+2 := by linarith
    exact add_nonneg zero_le_one (mul_nonneg H' ht.le)
  have hc : 0 ≤ c := mul_nonneg ht.le (by linarith)
  have nonemp : {r | ∃ U : RMat n d, Parseval U ∧ r = ridgeMinimum U t}.Nonempty := by
    obtain ⟨U,hU⟩ := ProjectorLimit.exists_parseval (by omega : d≤n)
    exact ⟨_,U,hU,rfl⟩
  have Hmin (U : RMat n d) : ridgeMinimum U t = ProjectorLimit.ridgeMinimum U t := by
    unfold ridgeMinimum ProjectorLimit.ridgeMinimum ProjectorLimit.costSet
    congr 1
    ext r
    simp [ridgeCost, ProjectorLimit.ridgeCost]
  have hle : ∀ r ∈ {r | ∃ U : RMat n d, Parseval U ∧ r = ridgeMinimum U t}, r ≤ B n d := by
    rintro _ ⟨U,hU,rfl⟩
    rw [Hmin]
    exact (ProjectorLimit.ridgeMinimum_le (ProjectorLimit.parseval_hasBasis U hU) ht).trans
      (le_csSup (ProjectorLimit.basisCost_bddAbove n d) ⟨U,hU,rfl⟩)
  constructor
  · exact csSup_le nonemp hle
  · unfold B
    apply csSup_le
    · obtain ⟨U,hU⟩ := ProjectorLimit.exists_parseval (by omega : d≤n)
      exact ⟨_,U,hU,rfl⟩
    · rintro _ ⟨U,hU,rfl⟩
      have hfinite : {r | ∃ J : Finset (Fin n), J.card=d ∧ r = ridgeCost U J t}.Finite :=
        (Set.finite_range (fun J => ridgeCost U J t)).subset (by rintro _ ⟨J,_,rfl⟩; exact ⟨J,rfl⟩)
      have hne : {r | ∃ J : Finset (Fin n), J.card=d ∧ r = ridgeCost U J t}.Nonempty := by
        obtain ⟨J,hJ,_⟩ := ProjectorLimit.parseval_hasBasis U hU
        exact ⟨_,J,hJ,rfl⟩
      obtain ⟨J,hJ,hJr⟩ := hne.csInf_mem hfinite
      have hmin : ridgeCost U J t ≤ ridgeMaximum n d t := by
        rw [← hJr]
        exact le_csSup ⟨B n d, hle⟩ ⟨U,hU,rfl⟩
      have hnon : 0 ≤ ridgeCost U J t := by
        change 0 ≤ ProjectorLimit.ridgeCost U J t
        rw [ProjectorLimit.ridgeCost_eq U J ht]
        exact sum_nonneg (fun i _ => inv_nonneg.mpr (add_nonneg ht.le
          ((ProjectorLimit.gram_posSemidef U J).eigenvalues_nonneg i)))
      exact (basisCost_le_ridge_square U hU J hJ hd ht).trans
        (add_le_add (mul_le_mul_of_nonneg_left hmin ha)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnon hmin 2) hc))

end VolumePaper.Ridge
