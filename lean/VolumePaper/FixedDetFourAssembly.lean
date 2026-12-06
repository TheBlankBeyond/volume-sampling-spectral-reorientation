import VolumePaper.DetFourTheorem
import VolumePaper.DetFourAsymptotics
import VolumePaper.FixedMatchedTheorem

namespace VolumePaper.DetFour
open VolumePaper.Model Filter
open scoped Topology

theorem any_split_verified : AnySplitBound := by
  intro d k s hd _ hs hsd U hU
  exact samplingMean_le rfl hd s hs hsd U hU

theorem det4_balanced_bound :
    ∀ d : ℕ, 1≤d → B (d+d) d ≤ (d:ℝ)^2/3+3*(d:ℝ)*Real.sqrt d :=
  det_four_balanced any_split_verified

theorem det4_unrestricted_limsup (d k : ℕ → ℕ)
    (hd : Tendsto d atTop atTop) (hk : Tendsto k atTop atTop) :
    Filter.limsup (fun j => C (d j+k j) (k j)) atTop ≤ 1/3 :=
  det_four_joint_limsup any_split_verified d k hd hk

end VolumePaper.DetFour

namespace VolumePaper.Design
open VolumePaper.Model Filter
open scoped Topology

/-- The full fixed-count corollary for the two matched families. -/
theorem fixed_matched :
    (∀ d : ℕ, 2≤d →
      (Tendsto (fun n : ℕ => fixedInfimum d n false) atTop (𝓝 (beta d/(d:ℝ))) ∧
        Tendsto (fun n : ℕ => fixedInfimum d n true) atTop (𝓝 ((1+beta d)/(1+(d:ℝ)))) ∧
        ∀ (side : Bool) (t : ℕ → ℝ), (∀ n, 0<t n) →
          (Tendsto (fun n => fixedPair d n side (t n)) atTop (𝓝 (fixedTarget d side)) ↔
            Tendsto (fun n : ℕ => (n:ℝ)*t n) atTop (𝓝 0)))) ∧
    fixedTarget 2 false=2/3 ∧ fixedTarget 2 true=7/9 := by
  apply fixed_matched_of_beta_gap
  intro d hd
  have h := VolumePaper.DetFour.det_four_beta_upper
    VolumePaper.DetFour.any_split_verified (by omega : 0<d)
  have hD : (2:ℝ)≤d := by exact_mod_cast hd
  linarith

end VolumePaper.Design
