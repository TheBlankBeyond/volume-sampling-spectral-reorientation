import VolumePaper.FixedEndInverseUpper
import VolumePaper.FixedEndDirectLimit

namespace VolumePaper.FixedEnd
open Filter Finset VolumePaper.Model
open scoped Topology
noncomputable section

theorem inverse_trial_in_unit_interval {r l : ℕ} (hl : 0<l) (a : Fin r→ℝ)
    (ha : ∀ i,0<a i) (s : ℝ) (hs : 0<s) :
    0 ≤ inverseTrialAt a s l ∧ inverseTrialAt a s l ≤ 1 := by
  constructor
  · unfold inverseTrialAt
    exact div_nonneg (mul_nonneg (inverse_game_nonnegative l s hs _)
      (trial_coefficient_positive a ha s hs l).le)
      (trial_coefficient_positive a ha s hs (l-1)).le
  · apply le_of_tendsto (inverse_positive_flat_trial hl a ha s hs).1
    exact Eventually.of_forall (fun i => by
      let n := r+(l+1+i)
      let w := inverseFlatSpectrum a (l+1+i) s
      let v i := (w i)⁻¹
      have vp (j : Fin n) : 0<v j := inv_pos.mpr (inverse_flat_positive a ha s hs (by omega) j)
      have hn : n-l<n := by dsimp [n]; omega
      change x v (n-l)/y v (n-l)≤1
      have pos : 0<y v (n-l) := div_pos (mul_pos (by positivity)
        (universal_elementary_positive (by omega) _ vp))
        (universal_elementary_positive hn.le _ vp)
      exact (div_le_iff₀ pos).mpr (by simpa using VolumePaper.Diffuse.x_le_volume_mean hn v vp))

theorem inverse_infimum_in_unit_interval {l : ℕ} (hl : 0<l) (R : Set ℕ) (h : 0∈R) :
    0 ≤ inverseInfimum l R ∧ inverseInfimum l R ≤ 1 := by
  let T := inverseTrialAt (fun _ : Fin 0 => 1) 1 l
  have mem : T∈inverseTrialValues l R := ⟨0,fun _ => 1,1,h,fun _ => one_pos,one_pos,rfl⟩
  have lower : 0∈lowerBounds (inverseTrialValues l R) := by
    rintro _ ⟨r,a,s,_,ha,hs,rfl⟩
    exact (inverse_trial_in_unit_interval hl a ha s hs).1
  exact ⟨le_csInf ⟨T,mem⟩ lower,
    (csInf_le ⟨0,lower⟩ mem).trans (inverse_trial_in_unit_interval hl (fun _ : Fin 0 => 1) (fun _ => one_pos) 1 one_pos).2⟩

theorem inverse_infimum_le_trial {l r : ℕ} (hl : 0<l) (R : Set ℕ) (hr : r∈R)
    (a : Fin r→ℝ) (ha : ∀ j,0<a j) (s : ℝ) (hs : 0<s) :
    inverseInfimum l R ≤ inverseTrialAt a s l := by
  apply csInf_le
  · use 0
    rintro _ ⟨r',a',s',_,ha',hs',rfl⟩
    exact (inverse_trial_in_unit_interval hl a' ha' s' hs').1
  · exact ⟨r,a,s,hr,ha,hs,rfl⟩

theorem inverse_trial_error {l r : ℕ} (hl : 0<l) (R : Set ℕ) (hr : r∈R)
    (a : Fin r→ℝ) (ha : ∀ j,0<a j) (s : ℝ) (hs : 0<s)
    (f B E : ℝ) (fp : 0≤f) (f1 : f≤1) (bp : 0≤B) (ep : 0≤E) :
    inverseInfimum l R-((1-f)+B+E)≤f*((1-B)*inverseTrialAt a s l-E) := by
  let T := inverseTrialAt a s l
  have low := inverse_infimum_le_trial hl R hr a ha s hs
  have tbound := inverse_trial_in_unit_interval hl a ha s hs
  have fl : (1-f)*T≤1-f := by simpa using mul_le_mul_of_nonneg_left tbound.2 (sub_nonneg.mpr f1)
  have Bp : 0≤B*T := mul_nonneg bp tbound.1
  have Bf : f*(B*T)≤B*T := by simpa using mul_le_mul_of_nonneg_right f1 Bp
  have Bt : B*T≤B := by simpa using mul_le_mul_of_nonneg_left tbound.2 bp
  have fe : f*E≤E := by simpa using mul_le_mul_of_nonneg_right f1 ep
  change _≤f*((1-B)*T-E)
  nlinarith only [low,fl,Bf,Bt,fe]

/-- Turns any uniform all-positive-spectrum lower approximation into
the physical unrestricted limit, using the checked flat trial upper. -/
theorem unrestricted_inverse_limit_of_uniform_lower {l : ℕ} (hl : 0<l)
    (lower : ∀ ε>0,∀ᶠ n : ℕ in atTop,inverseInfimum l Set.univ-ε≤C n (n-l)) :
    Tendsto (fun n : ℕ => C n (n-l)) atTop (𝓝 (inverseInfimum l Set.univ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [lower (ε/2) (by positivity),
    unrestricted_inverse_upper hl (inverseInfimum l Set.univ+ε/2) (by linarith)] with n h₁ h₂
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [h₁,h₂,hε]

#print axioms inverse_trial_in_unit_interval
#print axioms unrestricted_inverse_limit_of_uniform_lower

end
end VolumePaper.FixedEnd
