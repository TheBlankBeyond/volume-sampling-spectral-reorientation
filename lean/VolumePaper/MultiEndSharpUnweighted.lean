import VolumePaper.MultiEndWeighted
import VolumePaper.MultiEndLocalization
import Mathlib.Data.EReal.Operations

namespace VolumePaper.MultiEnd
open Finset Filter VolumePaper.Model
open scoped BigOperators Topology
noncomputable section

/-- Convert the bounded-scale, normalized weighted estimate into the
uniform sharp real lower comparison, on arbitrary positive spectra. -/
theorem unweighted_from_weighted {δ : ℝ} (δp : 0<δ) (weighted : WeightedLower δ) :
    ∀ ε : ℝ,0<ε → ∃ d : ℕ,∀ k m : ℕ,d≤min k m →
      ∀ v : Fin (k+m)→ℝ,(∀i,0<v i) →
        δ-ε≤Real.sqrt (min k m:ℕ)*rho v k := by
  classical
  intro ε ep
  let c := δ-ε
  by_cases cp : 0<c
  · by_contra! fail
    have atRank (i : ℕ) := fail (i+1)
    choose k m grows v pos cheap using atRank
    have km (i : ℕ) : k i<k i+m i := by have := grows i; omega
    choose w wpos order equal ratio using fun i => normalized_sorted_representative (km i) (v i) (pos i)
    let b := fun i => min (k i) (m i)
    let S := fun i => ∑j : Fin (m i), w i (j.natAdd (k i))
    let R := fun i => Real.sqrt (b i:ℝ)*rho (w i) (k i)/S i
    have inf : Tendsto b atTop atTop := tendsto_atTop.mpr (fun t =>
      (eventually_ge_atTop t).mono (fun i hi => by have := grows i; change t≤min (k i) (m i); omega))
    have cut (i : ℕ) : Real.sqrt (b i:ℝ)*rho (w i) (k i)≤c := by
      rw [ratio]
      exact (cheap i).le
    have s1 (i : ℕ) : 1≤S i := by
      have := grows i
      exact (normalized_mass_bounds (by omega) (by omega) (w i) (wpos i) (equal i)).1
    have Rc (i : ℕ) : R i≤c := by
      apply (div_le_iff₀ ((show (0:ℝ)<1 by norm_num).trans_le (s1 i))).mpr
      exact (cut i).trans ((le_mul_iff_one_le_right cp).mpr (s1 i))
    have R0 (i : ℕ) : 0≤R i := by
      have p : 0≤rho (w i) (k i) := div_nonneg (universal_x_nonnegative (km i).le (w i) (wpos i))
        (universal_y_positive (km i) (w i) (wpos i)).le
      exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) p) (zero_le_one.trans (s1 i))
    have low : δ≤liminf R atTop := weighted c cp k m w wpos order equal inf cut
    have up := liminf_le_of_frequently_le (f:=atTop) (u:=R)
      (Eventually.of_forall Rc).frequently ⟨0,eventually_map.mpr (Eventually.of_forall R0)⟩
    dsimp [c] at up
    linarith only [ep,low,up]
  · refine ⟨1,?_⟩
    intro k m h v vp
    have m0 : 0<m := by omega
    have p : 0≤rho v k := div_nonneg (universal_x_nonnegative (by omega) v vp)
      (universal_y_positive (by omega) v vp).le
    exact (le_of_not_gt cp).trans (mul_nonneg (Real.sqrt_nonneg _) p)

/-- The unweighted limit is extended-real, so it includes sequences
whose scaled ratios diverge to positive infinity. -/
theorem sharp_unweighted_liminf {δ : ℝ} (δp : 0<δ) (weighted : WeightedLower δ)
    (k m : ℕ→ℕ) (v : (i : ℕ)→Fin (k i+m i)→ℝ) (vp : ∀i j,0<v i j)
    (growth : Tendsto (fun i => min (k i) (m i)) atTop atTop) :
    (δ:EReal)≤liminf (fun i => ((Real.sqrt (min (k i) (m i):ℕ)*rho (v i) (k i):ℝ):EReal)) atTop := by
  let Z : ℕ→EReal := fun i => (Real.sqrt (min (k i) (m i):ℕ)*rho (v i) (k i):ℝ)
  have cap (ε : ℝ) (ep : 0<ε) : ((δ-ε:ℝ):EReal)≤liminf Z atTop := by
    obtain ⟨d,lower⟩ := unweighted_from_weighted δp weighted ε ep
    have ev := (tendsto_atTop.mp growth d).mono (fun i hi => EReal.coe_le_coe_iff.mpr (lower _ _ hi (v i) (vp i)))
    rw [liminf_eq]
    exact le_sSup ev
  change (δ:EReal)≤liminf Z atTop
  have zero := cap 1 (by norm_num)
  cases E : liminf Z atTop using EReal.rec with
  | bot =>
    exfalso
    rw [E] at zero
    exact (not_le_of_gt (EReal.bot_lt_coe (δ-1))) zero
  | top => simp
  | coe z =>
    rw [EReal.coe_le_coe_iff]
    by_contra! h
    have u := cap ((δ-z)/2) (by linarith only [h])
    rw [E,EReal.coe_le_coe_iff] at u
    linarith only [h,u]

#print axioms unweighted_from_weighted
#print axioms sharp_unweighted_liminf
end
end VolumePaper.MultiEnd
