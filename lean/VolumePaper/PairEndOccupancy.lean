import VolumePaper.IntegerOccupancy
import Mathlib.Data.Real.Sqrt

namespace VolumePaper.PairEnd

/-- Positive root of the integer occupancy equation for two identical counts
h and a singleton count l. -/
noncomputable def occupancyRoot (h l : ℝ) : ℝ := (Real.sqrt (l^2+8*h*l)-l)/2

theorem occupancy_spec {h l : ℝ} (hh : 0<h) (hl : 0<l) :
    0<occupancyRoot h l ∧ 2*h/(occupancyRoot h l+2*h)+l/(occupancyRoot h l+2*l)=1 := by
  have hdisc : 0≤l^2+8*h*l := by positivity
  have hs := Real.sq_sqrt hdisc
  have hp : l<Real.sqrt (l^2+8*h*l) := by
    rw [Real.lt_sqrt hl.le]
    nlinarith only [mul_pos hh hl]
  have hz : 0<occupancyRoot h l := by unfold occupancyRoot; linarith
  refine ⟨hz,(VolumeOccupancy.root_quadratic h l _ hh hl hz).2 ?_⟩
  unfold occupancyRoot
  nlinarith only [hs]

/-- Every residue transition for the balanced flat prefixes. Dividing the
three-dimensional occupancy root by prefix length is strictly decreasing. -/
theorem balanced_prefix_chain {h : ℝ} (hh : 1≤h) :
    let x := occupancyRoot h (h+1)
    let y := occupancyRoot (h+1) h
    x/(3*h-1) < h/(3*h-2) ∧ y/(3*h) < x/(3*h-1) ∧
    (h+1)/(3*h+1) < y/(3*h) := by
  let x := occupancyRoot h (h+1)
  let y := occupancyRoot (h+1) h
  have h0 : 0<h := by linarith
  have h1 : 0<h+1 := by linarith
  obtain ⟨hx,eqx⟩ := occupancy_spec h0 h1
  obtain ⟨hy,eqy⟩ := occupancy_spec h1 h0
  change 0<x at hx
  change 0<y at hy
  have px : x^2+(h+1)*x-2*h*(h+1)=0 := (VolumeOccupancy.root_quadratic _ _ _ h0 h1 hx).1 eqx
  have py : y^2+h*y-2*(h+1)*h=0 := (VolumeOccupancy.root_quadratic _ _ _ h1 h0 hy).1 eqy
  have hxcap : x≤h+1/3 := by
    by_contra! H
    have hh' : 0≤h+1/3 := by linarith
    have hs := mul_self_le_mul_self hh' H.le
    nlinarith only [px,hs,mul_le_mul_of_nonneg_left H.le h1.le]
  have hdm : 0<3*h-1 := by linarith
  have hd0 : 0<3*h := by linarith
  have hdp : 0<3*h+1 := by linarith
  change x/(3*h-1) < h/(3*h-2) ∧ y/(3*h) < x/(3*h-1) ∧ (h+1)/(3*h+1) < y/(3*h)
  refine ⟨(div_lt_div_iff₀ hdm (by linarith)).2 ?_,
    (div_lt_div_iff₀ hd0 hdm).2 ?_,(div_lt_div_iff₀ hdp hd0).2 ?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_right hxcap (show 0≤3*h-2 by linarith)]
  · by_contra! H
    have h₂ := mul_self_le_mul_self (mul_nonneg hx.le hd0.le) H
    have h₁ := mul_le_mul_of_nonneg_left H (mul_nonneg h0.le hdm.le)
    have aux := mul_le_mul_of_nonneg_left hxcap (show 0≤12*h^2 by positivity)
    nlinarith only [h₁,h₂,aux,congrArg (fun t : ℝ => t*(3*h)^2) px,
      congrArg (fun t : ℝ => t*(3*h-1)^2) py,mul_pos h0 hdm]
  · by_contra! H
    have h₂ := mul_self_le_mul_self (mul_nonneg hy.le hdp.le) H
    have h₁ := mul_le_mul_of_nonneg_left H (mul_nonneg h0.le hdp.le)
    nlinarith only [h₁,h₂,congrArg (fun t : ℝ => t*(3*h+1)^2) py,mul_pos h0 h1]

/-- Root divided by flat-prefix length. Index j starts at zero, representing
prefix length j+1 and total balanced occupancy j+3. -/
noncomputable def normalizedPrefix (j : ℕ) : ℝ :=
  let h : ℝ := (j/3 : ℕ)+1
  if j%3=0 then h/(3*h-2) else
    if j%3=1 then occupancyRoot h (h+1)/(3*h-1) else occupancyRoot (h+1) h/(3*h)

theorem normalizedPrefix_strictAnti : StrictAnti normalizedPrefix := by
  apply strictAnti_nat_of_succ_lt
  intro j
  let h : ℝ := (j/3 : ℕ)+1
  have hh : 1≤h := by dsimp [h]; linarith only [Nat.cast_nonneg (α:=ℝ) (j/3)]
  obtain ⟨h₀,h₁,h₂⟩ := balanced_prefix_chain hh
  rcases (show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega) with h0|h1|h2
  · have r : (j+1)%3=1 := by omega
    have d : (j+1)/3=j/3 := by omega
    simpa [normalizedPrefix,r,d,h0,h] using h₀
  · have r : (j+1)%3=2 := by omega
    have d : (j+1)/3=j/3 := by omega
    simpa [normalizedPrefix,r,d,h1,h] using h₁
  · have r : (j+1)%3=0 := by omega
    have d : (j+1)/3=j/3+1 := by omega
    simp only [normalizedPrefix,r,if_pos,d,Nat.cast_add,Nat.cast_one,h2,if_false,
      show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide]
    change (h+1)/(3*(h+1)-2) < occupancyRoot (h+1) h/(3*h)
    rw [show 3*(h+1)-2=3*h+1 by ring]
    exact h₂

end VolumePaper.PairEnd

