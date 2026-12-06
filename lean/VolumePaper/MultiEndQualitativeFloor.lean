import VolumePaper.MultiEndWeighted
import VolumePaper.MultiEndFiniteRange

namespace VolumePaper.MultiEnd
open Finset Filter VolumePaper.Model
open scoped BigOperators Topology

/-- A positive weighted lower limit supplies a uniform unweighted floor
at every dimension. The tail normalization gives mass at least one.
Bounded dimensions of the smaller count use the two elementary floors. -/
theorem weighted_lower_controls_floor {δ : ℝ} (hδ : 0<δ) (weighted : WeightedLower δ) :
    ∃ D : ℝ,0<D ∧ ∀{n k : ℕ},0<k → k<n → ∀v : Fin n → ℝ,(∀i,0<v i) →
      1/(D*Real.sqrt (min k (n-k):ℕ))≤rho v k := by
  classical
  have eventual : ∃d : ℕ,∀k m : ℕ,d≤min k m → ∀v : Fin (k+m) → ℝ,
      (∀i,0<v i) → Antitone v → elementary v (k+1)=elementary v k →
      δ/2≤Real.sqrt (min k m:ℕ)*rho v k := by
    by_contra! bad
    have fail (i : ℕ) := bad (i+1)
    choose k m grows v pos sorted norm cheap using fail
    let b (i : ℕ) := min (k i) (m i)
    let S (i : ℕ) := ∑j : Fin (m i),v i (j.natAdd (k i))
    let R (i : ℕ) := Real.sqrt (b i:ℝ)*rho (v i) (k i)/S i
    have inf : Tendsto b atTop atTop := tendsto_atTop.mpr (fun t =>
      (eventually_ge_atTop t).mono (fun i hi => by have := grows i; change t≤min (k i) (m i); omega))
    have ratio (i : ℕ) : 0≤rho (v i) (k i) := by
      have := grows i
      exact div_nonneg (universal_x_nonnegative (by omega) (v i) (pos i))
        (universal_y_positive (by omega) (v i) (pos i)).le
    have mass (i : ℕ) : 1≤S i := by
      have := grows i
      exact (normalized_mass_bounds (by omega) (by omega) (v i) (pos i) (norm i)).1
    have capped (i : ℕ) : R i≤δ/2 := by
      have mp : 0<S i := lt_of_lt_of_le zero_lt_one (mass i)
      apply (div_le_iff₀ mp).mpr
      exact (cheap i).le.trans ((le_mul_iff_one_le_right (by positivity : 0<δ/2)).mpr (mass i))
    have nonneg (i : ℕ) : 0≤R i := div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (ratio i))
      (zero_le_one.trans (mass i))
    have lower : δ≤liminf R atTop := weighted (δ/2) (by positivity) k m v pos sorted norm inf
      (fun i => (cheap i).le)
    have upper := liminf_le_of_frequently_le (f:=atTop) (u:=R)
      (Eventually.of_forall capped).frequently ⟨0,eventually_map.mpr (Eventually.of_forall nonneg)⟩
    linarith
  obtain ⟨d,after⟩ := eventual
  let D := max ((d:ℝ)+1) (2/δ)
  have big : (d:ℝ)+1≤D := le_max_left _ _
  have strong : 2/δ≤D := le_max_right _ _
  have dp : 0<D := lt_of_lt_of_le (by positivity : 0<(d:ℝ)+1) big
  refine ⟨D,dp,?_⟩
  intro n k hk hkn v hv
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hkn.le
  subst n
  rw [Nat.add_sub_cancel_left]
  let b := min k m
  have hm : 0<m := by omega
  have bp : 0<b := lt_min hk hm
  have sp : 0<Real.sqrt (b:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast bp)
  by_cases hd : d≤b
  · obtain ⟨w,hw,hs,hn,eq⟩ := normalized_sorted_representative hkn v hv
    have r := after k m hd w hw hs hn
    rw [eq] at r
    have coeff : 1/D≤δ/2 := by
      apply (div_le_div_iff₀ dp (by norm_num : (0:ℝ)<2)).mpr
      have z := (div_le_iff₀ hδ).mp strong
      linarith
    change 1/(D*Real.sqrt (b:ℝ)) ≤ rho v k
    rw [←div_div,div_le_iff₀ sp]
    simpa only [mul_comm] using coeff.trans r
  · have small : (b:ℝ)+1≤(d:ℝ)+1 := by gcongr; exact_mod_cast (show b≤d by omega)
    have root : 1≤Real.sqrt (b:ℝ) := (Real.one_le_sqrt).mpr (by exact_mod_cast (show 1≤b by omega))
    have denom : (b:ℝ)+1≤D*Real.sqrt (b:ℝ) :=
      (small.trans big).trans ((le_mul_iff_one_le_right dp).mpr root)
    have bound := one_div_le_one_div_of_le (by positivity : 0<(b:ℝ)+1) denom
    apply bound.trans
    by_cases lo : k≤m
    · simpa only [b,min_eq_left lo] using (finite_lower_scale_screen hk hm v hv).1
    · have be : b=m := min_eq_right (by omega)
      rw [be]
      exact (one_div_le_one_div_of_le (by exact_mod_cast hm : 0<(m:ℝ)) (by linarith)).trans
        (elementary_omission_floor hk hm v hv)

#print axioms weighted_lower_controls_floor
end VolumePaper.MultiEnd
