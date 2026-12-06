import VolumePaper.FixedEndTrialScale
import VolumePaper.DiffuseAverage

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model
open scoped BigOperators Topology Classical
noncomputable section

/-- Normalized direct trial values with their ordered positive heads.
The rank-zero trial has value one. -/
def directTrialValues (k : ℕ) (N : Set ℕ) : Set ℝ :=
  {z | z=1 ∨ ∃ (r : ℕ) (a : Fin r→ℝ),r∈N ∧ 0<r ∧ (∀ j,0<a j) ∧ Antitone a ∧ z=directTrial a k}

def directInfimum (k : ℕ) (N : Set ℕ) : ℝ := sInf (directTrialValues k N)

theorem directInfimum_bounds (k : ℕ) (N : Set ℕ) :
    0≤directInfimum k N ∧ directInfimum k N≤1 ∧ BddBelow (directTrialValues k N) := by
  have one : (1:ℝ)∈directTrialValues k N := Or.inl rfl
  have low (z : ℝ) (hz : z∈directTrialValues k N) : 0≤z := by
    rcases hz with rfl | ⟨r,a,_,_,ha,_,rfl⟩
    · norm_num
    have dc j := trial_coefficient_positive a ha 1 zero_lt_one j
    simp only [trial_coefficient_unit] at dc
    apply div_nonneg _ (mul_nonneg (by positivity) (dc _).le)
    apply mul_nonneg _ (dc _).le
    have h := EReal.toReal_nonneg (extended_design_nonneg (k:=k) (diagonal (fun i => (a i)⁻¹)))
    linarith
  have bb : BddBelow (directTrialValues k N) := ⟨0,low⟩
  exact ⟨le_csInf ⟨1,one⟩ low,csInf_le bb one,bb⟩

theorem directInfimum_le_trial {k r : ℕ} {N : Set ℕ} (hrN : r∈N) (hr : 0<r)
    (a : Fin r→ℝ) (ha : ∀ j,0<a j) (hm : Antitone a) (s : ℝ) (hs : 0<s) :
    directInfimum k N≤directTrialAt a s k := by
  rw [direct_trial_scale a ha s hs]
  exact csInf_le (directInfimum_bounds k N).2.2
    (Or.inr ⟨r,_,hrN,hr,fun i => div_pos (ha i) hs,fun _ _ h => div_le_div_of_nonneg_right (hm h) hs.le,rfl⟩)

theorem directInfimum_mono {k : ℕ} {P Q : Set ℕ} (h : P⊆Q) :
    directInfimum k Q≤directInfimum k P := by
  apply csInf_le_csInf (directInfimum_bounds k Q).2.2 (show (directTrialValues k P).Nonempty from ⟨1,Or.inl rfl⟩)
  rintro z (hz|⟨r,a,hr,pos,ha,hm,rfl⟩)
  · exact Or.inl hz
  · exact Or.inr ⟨r,a,h hr,pos,ha,hm,rfl⟩

/-- Every upper bound strictly larger than the direct variational infimum
holds for all sufficiently large physical dimensions. -/
theorem unrestricted_direct_upper {k : ℕ} (hk : 0<k) (c : ℝ)
    (hc : directInfimum k Set.univ<c) : ∀ᶠ n in atTop,C n k<c := by
  obtain ⟨z,hz,hzc⟩ := exists_lt_of_csInf_lt
    (show (directTrialValues k Set.univ).Nonempty from ⟨1,Or.inl rfl⟩) hc
  rcases hz with rfl | ⟨r,a,_,hr,ha,hm,rfl⟩
  · filter_upwards [eventually_ge_atTop (k+1)] with n hn
    have kn : k<n := by omega
    let v := fun _ : Fin n => (1:ℝ)
    have pos (i : Fin n) : 0<v i := zero_lt_one
    exact (universal_C_le_rho kn v pos).trans_lt
      (((div_le_one (universal_y_positive kn v pos)).mpr (VolumePaper.Diffuse.x_le_volume_mean kn v pos)).trans_lt hzc)
  · obtain ⟨B,_,bound⟩ := direct_positive_flat_trial hr hk a ha hm
    simpa only [add_sub_cancel] using bound (c-directTrial a k) (sub_pos.mpr hzc)

end
end VolumePaper.FixedEnd
