import VolumePaper.FixedEndDirectComparison
import VolumePaper.FixedEndDirectSymmetry

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model
open scoped BigOperators Topology Classical
noncomputable section

/-- Explicit lower rank and dimension cutoffs for *every* original positive
spectrum, and therefore for its physical extremal constant. -/
theorem unrestricted_direct_lower {k M : ℕ} (hk : 0<k) (hM : 8*(k+1)≤M) :
    let R := bandRank k M (M+1)
    ∀ n : ℕ,R+(R+1).choose 2+1≤n →
      directInfimum k (Set.Iic R)-(3+2*((k:ℝ)+1))*(M:ℝ)⁻¹≤C n k := by
  let R := bandRank k M (M+1)
  dsimp only
  intro n hn
  change R+(R+1).choose 2+1≤n at hn
  have rank_le (j : ℕ) : k<bandRank k M j := by
    induction j with
    | zero => exact Nat.lt_succ_self k
    | succ j ih =>
      change k<bandRank k M j+1+k*((bandRank k M j+1).choose 2)*M^3
      omega
  have kn : k<n := by have := rank_le (M+1); change k<R at this; omega
  apply le_csInf
  · exact ⟨_,fun _ => 1,fun _ => zero_lt_one,rfl⟩
  rintro z ⟨v,hv,rfl⟩
  obtain ⟨w,hp,ord,mass,ym,rat⟩ := normalized_sorted_direct kn v hv
  have norm : massAfter w k=1 := (mass_after_initial kn.le w).trans mass
  rw [←rat]
  exact bounded_rank_direct_comparison hk hM w hp ord norm ym hn

/-- The direct half of the unrestricted fixed-count limit in Theorem 11.1,
with an infimum over all ranks, every unsorted positive head spectrum, and
every positive dust mass. The zero-rank trial is included as a genuine
zero-dimensional game. -/
theorem unrestricted_direct_limit {k : ℕ} (hk : 0<k) :
    Tendsto (fun n => C n k) atTop
      (𝓝 (sInf {z : ℝ | ∃ (r : ℕ) (a : Fin r→ℝ) (s : ℝ),
        (∀ j,0<a j) ∧ 0<s ∧ z=directTrialAt a s k})) := by
  rw [←unrestricted_direct_trial_values]
  change Tendsto _ _ (𝓝 (directInfimum k Set.univ))
  apply tendsto_order.mpr
  refine ⟨?_,unrestricted_direct_upper hk⟩
  intro c hc
  let G := directInfimum k Set.univ
  let K := 3+2*((k:ℝ)+1)
  have pos : 0<G-c := sub_pos.mpr hc
  obtain ⟨m,hm⟩ := exists_nat_gt (K/(G-c))
  let M := 8*(k+1)+m
  have cut : 8*(k+1)≤M := by dsimp [M]; omega
  have mp : 0<(M:ℝ) := by exact_mod_cast (show 0<M by dsimp [M]; omega)
  have mM : (m:ℝ)≤M := by exact_mod_cast (show m≤M by dsimp [M]; omega)
  have small : K*(M:ℝ)⁻¹<G-c := by
    rw [←div_eq_mul_inv,div_lt_iff₀ mp]
    have e := (div_lt_iff₀ pos).mp (hm.trans_le mM)
    linarith [mul_comm (M:ℝ) (G-c)]
  let R := bandRank k M (M+1)
  filter_upwards [eventually_ge_atTop (R+(R+1).choose 2+1)] with n hn
  have inf : G≤directInfimum k (Set.Iic R) := directInfimum_mono (Set.subset_univ _)
  have low := unrestricted_direct_lower hk cut n hn
  change directInfimum k (Set.Iic R)-K*(M:ℝ)⁻¹≤C n k at low
  linarith

#print axioms unrestricted_direct_limit
end
end VolumePaper.FixedEnd
