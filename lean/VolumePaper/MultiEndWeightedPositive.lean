import VolumePaper.MultiEndWeightedRefinement
import VolumePaper.MultiEndPhysicalFloor

namespace VolumePaper.MultiEnd
open Finset Filter VolumePaper.Model
open scoped BigOperators Topology

/-- An explicit absolute weighted lower rate for every normalized
small-count sequence, allowing the performance bound and aspect to vary
independently in the quantifiers of WeightedLower. -/
theorem physical_weighted_lower : WeightedLower (1/200000000) := by
  intro A ap k m v pos sorted norm grows cheap
  obtain ⟨M,mp,d,localized⟩ := physical_tail_mass A ap
  obtain ⟨d₀,strong⟩ := bounded_weight_refinement (show 0<2*A by positivity) mp
  let b (i : ℕ) := min (k i) (m i)
  let S (i : ℕ) := ∑j : Fin (m i),v i (j.natAdd (k i))
  let R (i : ℕ) := Real.sqrt (b i:ℝ)*rho (v i) (k i)
  let W (i : ℕ) := R i/S i
  have large : ∀ᶠ i in atTop,max 1 (max d d₀)≤b i := tendsto_atTop.mp grows _
  have result : ∀ᶠ i in atTop,1/200000000≤W i ∧ W i≤A := by
    filter_upwards [large] with i hi
    have bk : b i≤k i := min_le_left _ _
    have bm : b i≤m i := min_le_right _ _
    have hk : 0<k i := by omega
    have hm : 0<m i := by omega
    have small := localized (k i) (m i) (by change d≤b i; omega) (v i) (pos i) (sorted i) (norm i) (cheap i)
    have wM := (tail_weight_comparison hm (v i) (pos i) (sorted i)).2.1.trans small
    have kp : 0<(k i:ℝ) := by exact_mod_cast hk
    have sp := Real.sqrt_pos.mpr (show 0<(b i:ℝ) by exact_mod_cast (show 0<b i by omega))
    let H := x (v i) (k i)
    let q := H/(k i:ℝ)
    have ex := universal_elementary_positive (by omega : k i≤k i+m i) (v i) (pos i)
    have den : y (v i) (k i)=(k i+1:ℝ) := by simp [y,norm i,ex.ne']
    have nn : 0≤H := universal_x_nonnegative (by omega) (v i) (pos i)
    have rn : 0≤R i := mul_nonneg sp.le (by rw [rho,den]; positivity)
    have ee : R i*((k i:ℝ)+1)=Real.sqrt (b i:ℝ)*H := by
      dsimp only [R,rho]
      rw [den,mul_assoc,div_mul_cancel₀ _ (by positivity)]
    have loss : q*Real.sqrt (b i:ℝ)≤2*R i := by
      apply le_of_mul_le_mul_right (a:=(k i:ℝ)) _ kp
      have eq : q*Real.sqrt (b i:ℝ)*(k i:ℝ)=Real.sqrt (b i:ℝ)*H := by
        dsimp only [q]; field_simp
      have ge : (1:ℝ)≤k i := by exact_mod_cast hk
      linarith only [eq,ee,mul_le_mul_of_nonneg_left ge rn]
    have afford : q≤2*A/Real.sqrt (b i:ℝ) := by
      apply (le_div_iff₀ sp).mpr
      exact loss.trans (mul_le_mul_of_nonneg_left (cheap i) (by norm_num))
    have hard := strong (k i) (m i) (by change d₀≤b i; omega) (v i) (pos i) (sorted i) (norm i) afford wM
    change S i≤100000000*(q*Real.sqrt (b i:ℝ)) at hard
    have base : 1≤S i := (normalized_mass_bounds hk hm (v i) (pos i) (norm i)).1
    have spos : 0<S i := lt_of_lt_of_le zero_lt_one base
    constructor
    · apply (le_div_iff₀ spos).mpr
      linarith only [hard,loss]
    · apply (div_le_iff₀ spos).mpr
      exact (cheap i).trans (le_mul_of_one_le_right ap.le base)
  have upper : IsBoundedUnder (·≤·) atTop W := ⟨A,eventually_map.mpr (result.mono (fun _ z => z.2))⟩
  exact le_liminf_of_le upper.isCoboundedUnder_ge (result.mono (fun _ z => z.1))

#print axioms physical_weighted_lower
end VolumePaper.MultiEnd

