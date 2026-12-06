import VolumePaper.FixedEndPairBalancedLimits
import VolumePaper.FixedEndPairBalancedStrict
import VolumePaper.FixedEndPairConcentratedContradiction
import VolumePaper.PairEndBounds

namespace VolumePaper.FixedEnd.PairLocal
open Finset Filter VolumePaper.Model VolumePaper.PairEnd
open scoped Topology BigOperators
noncomputable section

/-- The normalized three-bin finite inverse target in dimension n. -/
def balancedInverseValue (n : ℕ) : ℝ :=
  (n:ℝ)*((1+occupancyRoot ((doubleCount n:ℝ)/(n:ℝ)) ((singletonCount n:ℝ)/(n:ℝ)))/2)/((n:ℝ)-1)

theorem balanced_inverse_value_limit :
    Tendsto balancedInverseValue atTop (𝓝 (2/3)) := by
  have sm : Tendsto (fun n : ℕ => (2/3:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x:=(2/3:ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have both (a : ℕ→ℕ) (bound : ∀n,3≤n → |(a n:ℝ)/(n:ℝ)-1/3|≤2/(3*(n:ℝ))) :
      Tendsto (fun n : ℕ => (a n:ℝ)/(n:ℝ)) atTop (𝓝 (1/3)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [eventually_ge_atTop 3,sm.eventually_lt_const he] with n hn hnε
    rw [Real.dist_eq]
    exact (bound n hn).trans_lt (by convert hnε using 1 <;> ring)
  have hd := both doubleCount (fun n hn => (count_frequency_bound n hn).2)
  have hp := both singletonCount (fun n hn => (count_frequency_bound n hn).1)
  have cont : Continuous (fun x : ℝ×ℝ => (1+occupancyRoot x.1 x.2)/2) := by
    unfold occupancyRoot
    fun_prop
  have z : (1+occupancyRoot (1/3) (1/3))/2=2/3 := by norm_num [occupancyRoot]
  have θ := (cont.tendsto ((1/3,1/3):ℝ×ℝ)).comp (hd.prodMk_nhds hp)
  change Tendsto (fun n : ℕ => (1+occupancyRoot ((doubleCount n:ℝ)/(n:ℝ)) ((singletonCount n:ℝ)/(n:ℝ)))/2) atTop (𝓝 ((1+occupancyRoot (1/3) (1/3))/2)) at θ
  rw [z] at θ
  have u : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)-1)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (by
      apply tendsto_atTop.2
      intro M
      filter_upwards [tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R:=ℝ)) (M+1)] with n hn
      linarith only [hn])
  have val := (u.const_add 1).mul θ
  rw [add_zero,one_mul] at val
  apply val.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2:ℝ)≤n := by exact_mod_cast hn
  dsimp [balancedInverseValue]
  field_simp [show (n:ℝ)-1≠0 by linarith]
  <;> ring

/-- All original positive spectra strictly exceed the balanced inverse
target, for every sufficiently large dimension. -/
theorem eventual_inverse_positive_strict :
    ∀ᶠ n : ℕ in atTop,∀v : Fin n→ℝ,(∀i,0<v i) → balancedInverseValue n<rho v (n-2) := by
  have bound := all_positive_strict_of_concentrated (fun k => balancedInverseValue (k+2))
    (balanced_inverse_value_limit.comp (tendsto_add_atTop_nat 2)) (by
      intro k hk kp w wp norm ord u0 v0
      let L := fun j => makeBalancedLayout (show 0<k j by have := kp j; omega) (w j) (ord j)
      obtain ⟨hl,pl,ul,vl,ct,tp⟩ := make_balanced_sequence kp hk ord wp norm u0 v0
      have el := balanced_elementary_limit L (fun j i => (wp j i).le) norm ul vl
      have strict := balanced_sequence_strict hk w wp norm L hl pl ul vl (Eventually.of_forall tp) ct el
      filter_upwards [strict] with j hj
      have labels := make_balanced_labels (show 0<k j by have := kp j; omega) (w j) (ord j)
      have p : (L j).P=_ := labels.1
      have h : (L j).h=_ := labels.2.1
      unfold balancedInverseValue
      rw [←p,←h]
      convert hj using 2
      <;> push_cast
      <;> ring)
  obtain ⟨K,hK⟩ := eventually_atTop.1 bound
  filter_upwards [eventually_ge_atTop (K+2)] with n hn
  obtain ⟨k,rfl⟩ : ∃k,k+2=n := ⟨n-2,by omega⟩
  simpa only [Nat.add_sub_cancel] using hK k (by omega)

theorem eventual_inverse_infimum_lower :
    ∀ᶠ n : ℕ in atTop,balancedInverseValue n≤C n (n-2) := by
  filter_upwards [eventual_inverse_positive_strict] with n hn
  apply le_csInf
  · exact ⟨rho (fun _ : Fin n => 1) (n-2),fun _ => 1,fun _ => zero_lt_one,rfl⟩
  rintro _ ⟨v,vp,rfl⟩
  exact (hn v vp).le

theorem balanced_inverse_value_divisible {n : ℕ} (hn : 4≤n) (hd : 3∣n) :
    balancedInverseValue n=2*n/(3*((n:ℝ)-1)) := by
  have rem : n%3=0 := Nat.mod_eq_zero_of_dvd hd
  have c : 3*(n/3)=n := by omega
  have f : ((n/3:ℕ):ℝ)/(n:ℝ)=1/3 := by
    have eq : (3:ℝ)*((n/3:ℕ):ℝ)=(n:ℝ) := by exact_mod_cast c
    have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    field_simp [pos.ne']
    linarith
  unfold balancedInverseValue
  simp only [doubleCount,singletonCount,rem,show (0:ℕ)≠2 by decide,show (0:ℕ)≠1 by decide,
    if_false,Nat.add_zero,f]
  rw [occupancy_root_equal (by norm_num : (0:ℝ)<1/3)]
  have N4 : (4:ℝ)≤n := by exact_mod_cast hn
  field_simp [show (n:ℝ)-1≠0 by linarith]
  <;> ring

/-- On the divisible-by-three dimensions the infimum is sharp, no
positive spectrum attains it, and the positive matched ray tends to it. -/
theorem eventual_divisible_inverse_exact :
    ∀ᶠ n : ℕ in atTop,3∣n →
      C n (n-2)=2*n/(3*((n:ℝ)-1)) ∧
      (∀v : Fin n→ℝ,(∀i,0<v i) → 2*n/(3*((n:ℝ)-1))<rho v (n-2)) ∧
      Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (Nat.sub_le n (n-2))) t) (n-2))
        (𝓝[>] (0:ℝ)) (𝓝 (2*n/(3*((n:ℝ)-1)))) := by
  filter_upwards [eventually_ge_atTop 4,eventual_inverse_infimum_lower,eventual_inverse_positive_strict] with n hn hl hs
  intro hd
  rw [balanced_inverse_value_divisible hn hd] at hl hs
  exact ⟨le_antisymm (finite_upper hn).2 hl,hs,(divisible_matched_limits hn hd).2⟩

/-- In every dimension whose balanced planar frame value is sharp, all
three conclusions follow, including the limit on the actual physical ray. -/
theorem eventual_inverse_exact_of_frame :
    ∀ᶠ n : ℕ in atTop,B n 2/(2*((n:ℝ)-1))=balancedInverseValue n →
      C n (n-2)=balancedInverseValue n ∧
      (∀v : Fin n→ℝ,(∀i,0<v i) → balancedInverseValue n<rho v (n-2)) ∧
      Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (Nat.sub_le n (n-2))) t) (n-2))
        (𝓝[>] (0:ℝ)) (𝓝 (balancedInverseValue n)) := by
  filter_upwards [eventually_ge_atTop 4,eventual_inverse_infimum_lower,eventual_inverse_positive_strict] with n hn hl hs
  intro he
  have M := projector_boundary (n:=n) (k:=n-2) (by omega) (by omega)
  have val : B n (n-(n-2))/(((n-(n-2):ℕ):ℝ)*(((n-2:ℕ):ℝ)+1))=balancedInverseValue n := by
    rw [show n-(n-2)=2 by omega,Nat.cast_sub (by omega : 2≤n)]
    push_cast
    rw [show (n:ℝ)-2+1=(n:ℝ)-1 by ring,he]
  rw [val] at M
  exact ⟨le_antisymm M.2 hl,hs,M.1⟩

end
end VolumePaper.FixedEnd.PairLocal

