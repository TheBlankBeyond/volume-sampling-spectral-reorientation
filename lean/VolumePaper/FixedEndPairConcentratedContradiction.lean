import VolumePaper.PairEndInverseTheorem

namespace VolumePaper.FixedEnd.PairLocal
open Matrix Finset Filter VolumePaper.Model VolumePaper.PairTail VolumePaper.PairEnd
open scoped Topology BigOperators
noncomputable section

/-- Spectral rigidity forces every hypothetical sequence violating a
candidate finite inverse bound into the balanced two-atom regime. A strict
lower bound there therefore holds for every positive spectrum eventually. -/
theorem all_positive_strict_of_concentrated (b : ℕ→ℝ) (bl : Tendsto b atTop (𝓝 (2/3)))
    (near : ∀ (k : ℕ→ℕ),Tendsto k atTop atTop → (∀j,1<k j) →
      ∀w : (j : ℕ)→Fin (k j+2)→ℝ,(∀j i,0<w j i) → (∀j,∑i,w j i=1) → (∀j,Antitone (w j)) →
        Tendsto (fun j => w j 0) atTop (𝓝 (1/2)) → Tendsto (fun j => w j 1) atTop (𝓝 (1/2)) →
        ∀ᶠ j in atTop,b (k j)<rho (fun i => (w j i)⁻¹) (k j)) :
    ∀ᶠ k : ℕ in atTop,∀v : Fin (k+2)→ℝ,(∀i,0<v i) → b k<rho v k := by
  by_contra fail
  have freq : ∃ᶠ k : ℕ in atTop,∃v : Fin (k+2)→ℝ,(∀i,0<v i) ∧ rho v k≤b k := by
    simpa only [Filter.Frequently,not_exists,not_and,not_le] using fail
  obtain ⟨k,hk,obs⟩ := subseq_forall_of_frequently (x:=id)
    (p:=fun k : ℕ => 1<k ∧ ∃v : Fin (k+2)→ℝ,(∀i,0<v i) ∧ rho v k≤b k) tendsto_id
      (by simpa only [and_comm] using freq.and_eventually (eventually_gt_atTop 1))
  change Tendsto k atTop atTop at hk
  choose v vp low using fun j => (obs j).2
  let w (j : ℕ) := orderedInverse (v j)
  have sorted j := ordered_inverse_representation (v j) (vp j)
  have limitC : Tendsto (fun j => C (k j+2) (k j)) atTop (𝓝 (2/3)) := by
    have nlim : Tendsto (fun j => k j+2) atTop atTop := (tendsto_add_atTop_nat 2).comp hk
    simpa only [Nat.add_sub_cancel] using inverse_pair_infimum_limit.comp nlim
  have limitR : Tendsto (fun j => rho (v j) (k j)) atTop (𝓝 (2/3)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le limitC (bl.comp hk)
      (fun j => universal_C_le_rho (by omega) _ (vp j)) low
  have limitW : Tendsto (fun j => rho (fun i => (w j i)⁻¹) (k j)) atTop (𝓝 (2/3)) :=
    limitR.congr fun j => (sorted j).2.2.2.symm
  have rig := (inverse_rigidity_iff hk w (fun j => (sorted j).1) (fun j => (sorted j).2.1)
    (fun j => (sorted j).2.2.1)).mp limitW
  have strict := near k hk (fun j => (obs j).1) w (fun j => (sorted j).1) (fun j => (sorted j).2.1)
    (fun j => (sorted j).2.2.1) rig.1 rig.2
  obtain ⟨j,hj⟩ := strict.exists
  exact (not_lt_of_ge (low j)) ((sorted j).2.2.2 ▸ hj)

end
end VolumePaper.FixedEnd.PairLocal

