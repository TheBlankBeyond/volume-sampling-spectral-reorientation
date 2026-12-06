import VolumePaper.MultiEndNormalize
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup

namespace VolumePaper.MultiEnd
open Finset Filter VolumePaper.Model
open scoped BigOperators Topology

/-- The weighted positive-spectrum liminf in Theorem 8.3 restricted to
its normalized descending spectra of bounded scaled ratio. -/
def WeightedLower (δ : ℝ) : Prop :=
  ∀ (A : ℝ),0<A → ∀ (k m : ℕ → ℕ) (v : (i : ℕ) → Fin (k i+m i) → ℝ),
    (∀i j,0<v i j) → (∀i,Antitone (v i)) →
    (∀i,elementary (v i) (k i+1)=elementary (v i) (k i)) →
    Tendsto (fun i => min (k i) (m i)) atTop atTop →
    (∀i,Real.sqrt (min (k i) (m i):ℕ)*rho (v i) (k i)≤A) →
    δ ≤ liminf (fun i => Real.sqrt (min (k i) (m i):ℕ)*rho (v i) (k i) /
      (∑j : Fin (m i),v i (j.natAdd (k i)))) atTop

/-- A positive weighted liminf forces an eventual uniform tail-mass
bound at every fixed hard-scale budget. The contradiction constructs
a genuine sequence of positive spectra with diverging smaller count. -/
theorem weighted_lower_controls_mass {δ : ℝ} (hδ : 0<δ) (weighted : WeightedLower δ) :
    ∀A : ℝ,0<A → ∃ M : ℝ,0<M ∧ ∃ d : ℕ,∀ k m : ℕ,d≤min k m →
      ∀w : Fin (k+m) → ℝ,(∀i,0<w i) → Antitone w → elementary w (k+1)=elementary w k →
      Real.sqrt (min k m:ℕ)*rho w k≤A → ∑j : Fin m,w (j.natAdd k)≤M := by
  classical
  intro A hA
  by_contra! neg
  have bad (i : ℕ) := neg ((i:ℝ)+1) (by positivity) (i+1)
  choose k m growing v pos sorted norm affordable heavy using bad
  let b (i : ℕ) := min (k i) (m i)
  let S (i : ℕ) := ∑j : Fin (m i),v i (j.natAdd (k i))
  let R (i : ℕ) := Real.sqrt (b i:ℝ)*rho (v i) (k i)/S i
  have inf : Tendsto b atTop atTop := tendsto_atTop.mpr (fun t =>
    (eventually_ge_atTop t).mono (fun i hi => by have := growing i; change t≤min (k i) (m i); omega))
  have lb : δ≤liminf R atTop := weighted A hA k m v pos sorted norm inf affordable
  have nz i : 0<S i := by have h := heavy i; change (i:ℝ)+1<S i at h; linarith only [h,Nat.cast_nonneg (α:=ℝ) i]
  have upper i : R i ≤ A*(1/((i:ℝ)+1)) := by
    change _/S i≤_
    rw [←mul_div_assoc,mul_one]
    apply (div_le_div_of_nonneg_right (affordable i) (nz i).le).trans
    exact div_le_div_of_nonneg_left hA.le (by positivity) (heavy i).le
  have lower i : 0≤R i := by
    have h := growing i
    have hm : 0<m i := by omega
    have up : 0≤rho (v i) (k i) := div_nonneg
      (universal_x_nonnegative (by omega) (v i) (pos i))
      (universal_y_positive (by omega) (v i) (pos i)).le
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) up) (nz i).le
  have tend : Tendsto (fun i : ℕ => A*(1/((i:ℝ)+1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=A)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have zero : Tendsto R atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tend lower upper
  rw [zero.liminf_eq] at lb
  exact (not_le_of_gt hδ) lb

#print axioms weighted_lower_controls_mass
end VolumePaper.MultiEnd
