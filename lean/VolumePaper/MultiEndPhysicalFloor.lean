import VolumePaper.MultiEndPhysicalLocalization

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators

/-- An absolute finite small-count floor on the original unrestricted
positive-spectrum game at every aspect. -/
theorem physical_small_count_floor :
    ∃ D : ℝ,0<D ∧ ∀{n k : ℕ},0<k → k<n → ∀v : Fin n→ℝ,(∀j,0<v j) →
      1/(D*Real.sqrt (min k (n-k):ℕ))≤rho v k := by
  obtain ⟨_,T,_,tp,d,quant⟩ := normalized_physical_localization (by norm_num : (0:ℝ)<1)
  let D := max ((d:ℝ)+1) (max 1 T)
  have td : T≤D := (le_max_right 1 T).trans (le_max_right _ _)
  have one : 1≤D := (le_max_left 1 T).trans (le_max_right _ _)
  have dp : 0<D := lt_of_lt_of_le zero_lt_one one
  refine ⟨D,dp,?_⟩
  intro n k hk hkn v vp
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hkn.le
  subst n
  rw [Nat.add_sub_cancel_left]
  let b := min k m
  have hm : 0<m := by omega
  have bp : 0<b := lt_min hk hm
  have br : (0:ℝ)<b := by exact_mod_cast bp
  have sp := Real.sqrt_pos.mpr br
  have root : 1≤Real.sqrt (b:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast bp)
  by_cases big : d≤b
  · obtain ⟨w,wp,hs,norm,eq⟩ := normalized_sorted_representative hkn v vp
    let R := Real.sqrt (b:ℝ)*rho w k
    have rn : 0≤R := mul_nonneg sp.le (div_nonneg (universal_x_nonnegative (by omega) w wp) (universal_y_positive hkn w wp).le)
    have lower : 1≤D*R := by
      by_cases affordable : R≤1
      · have q := (quant k m big w wp hs norm affordable).2
        have s := (normalized_mass_bounds hk hm w wp norm).1
        exact (s.trans q).trans (mul_le_mul_of_nonneg_right td rn)
      · calc (1:ℝ) ≤ R := le_of_not_ge affordable
             _ = 1*R := (one_mul _).symm
             _ ≤ D*R := mul_le_mul_of_nonneg_right one rn
    change 1/(D*Real.sqrt (b:ℝ))≤rho v k
    rw [←eq,div_le_iff₀ (mul_pos dp sp)]
    dsimp only [R] at lower
    linarith only [lower]
  · have small : (b:ℝ)+1≤(d:ℝ)+1 := by gcongr; exact_mod_cast (show b≤d by omega)
    have den : (b:ℝ)+1≤D*Real.sqrt (b:ℝ) :=
      (small.trans (le_max_left _ _)).trans (le_mul_of_one_le_right dp.le root)
    apply (one_div_le_one_div_of_le (by positivity : 0<(b:ℝ)+1) den).trans
    by_cases lo : k≤m
    · simpa only [b,min_eq_left lo] using (finite_lower_scale_screen hk hm v vp).1
    · have be : b=m := min_eq_right (by omega)
      rw [be]
      exact (one_div_le_one_div_of_le (by exact_mod_cast hm : 0<(m:ℝ)) (by linarith)).trans (elementary_omission_floor hk hm v vp)

/-- Uniform normalized tail localization at each fixed physical performance scale. -/
theorem physical_tail_mass : ∀A : ℝ,0<A → ∃ M : ℝ,0<M ∧ ∃d : ℕ,∀ k m : ℕ,d≤min k m →
    ∀v : Fin (k+m)→ℝ,(∀j,0<v j) → Antitone v → elementary v (k+1)=elementary v k →
    Real.sqrt (min k m:ℕ)*rho v k≤A → (∑j : Fin m,v (j.natAdd k))≤M := by
  intro A ap
  obtain ⟨M,_,mp,_,d,major⟩ := normalized_physical_localization ap
  exact ⟨M,mp,d,fun k m big v vp hs norm affordable => (major k m big v vp hs norm affordable).1⟩

#print axioms physical_small_count_floor
#print axioms physical_tail_mass
end VolumePaper.MultiEnd

