import VolumePaper.PairEndBlockLimits
import Mathlib.Data.Nat.Sqrt

namespace VolumePaper.PairEnd
open Filter
open scoped Topology

theorem reserve_dimensions (N : ℕ → ℕ) (hn : Tendsto N atTop atTop) (hN : ∀j,9≤N j) :
    ∃ R D : ℕ → ℕ,(∀j,3+R j+D j=N j) ∧ (∀j,0<D j) ∧ Tendsto R atTop atTop ∧
      Tendsto D atTop atTop ∧ Tendsto (fun j => (D j:ℝ)/N j) atTop (𝓝 1) := by
  let R (j : ℕ) := Nat.sqrt (N j)
  let D (j : ℕ) := N j-(3+R j)
  have hlo (j) : 2≤R j := Nat.le_sqrt.mpr (by have := hN j; omega)
  have hsq j : R j*R j≤N j := Nat.sqrt_le _
  have h2 j : 2*R j≤N j := (Nat.mul_le_mul_right _ (hlo j)).trans (hsq j)
  have hbound j : 3+R j<N j := by have := h2 j; have := hN j; omega
  have eq j : 3+R j+D j=N j := by dsimp [D]; have := hbound j; omega
  have hR : Tendsto R atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    exact (hn.eventually_ge_atTop (M*M)).mono (fun j hj => Nat.le_sqrt.mpr hj)
  have hD : Tendsto D atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [hn.eventually_ge_atTop (2*M+6)] with j hj
    have := eq j
    have := h2 j
    omega
  have hNr : Tendsto (fun j => (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hRr : Tendsto (fun j => (R j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hR
  have r0 : Tendsto (fun j => (R j:ℝ)/N j) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hRr) (fun _ => by positivity)
    intro j
    have hn' : 0<(N j:ℝ) := by exact_mod_cast (show 0<N j by have := hN j; omega)
    have hr' : 0<(R j:ℝ) := by exact_mod_cast (show 0<R j by have := hlo j; omega)
    apply (div_le_div_iff₀ hn' hr').mpr
    simpa only [one_mul] using (show (R j:ℝ)*R j≤N j by exact_mod_cast hsq j)
  have H := (tendsto_const_nhds (x:=(1:ℝ))).sub (((tendsto_const_nhds (x:=(3:ℝ))).div_atTop hNr).add r0)
  simp only [add_zero,sub_zero] at H
  refine ⟨R,D,eq,fun j => Nat.sub_pos_of_lt (hbound j),hR,hD,H.congr ?_⟩
  intro j
  change 1-(3/(N j:ℝ)+(R j:ℝ)/N j)=(D j:ℝ)/N j
  have hn' : (N j:ℝ)≠0 := by exact_mod_cast (show N j≠0 by have := hN j; omega)
  have HH : (3:ℝ)+R j+D j=N j := by exact_mod_cast eq j
  field_simp
  linarith only [HH]

end VolumePaper.PairEnd
