import VolumePaper.FixedEndPairLocalData
import Mathlib.Topology.Instances.Real.Lemmas

namespace VolumePaper.FixedEnd.PairLocal
open Matrix Finset Filter VolumePaper.Model
open scoped Topology BigOperators
noncomputable section

namespace BalancedLayout

variable {k : ℕ} {w : Fin (k+2)→ℝ}

theorem pile_nonnegative (L : BalancedLayout w) (wp : ∀i,0≤w i) (g : Fin 3) : 0≤L.T g :=
  sum_nonneg (fun j _ => wp _)

theorem pile_bound (L : BalancedLayout w) (wp : ∀i,0≤w i) (norm : ∑i,w i=1) (g : Fin 3) :
    L.T g≤L.t := by
  rw [←L.total_piles norm]
  exact single_le_sum (fun j _ => L.pile_nonnegative wp j) (mem_univ g)

theorem cross_pile_bound (L : BalancedLayout w) (wp : ∀i,0≤w i) (norm : ∑i,w i=1)
    (g h : Fin 3) (ne : g≠h) {ni nj : ℝ} (ni1 : ni≤L.cap g) (nj1 : nj≤L.cap h) :
    ni+nj≤(1+(4/(L.d g:ℝ)+4/(L.d h:ℝ)))*L.t := by
  have sum : L.T g+L.T h≤L.t := by
    rw [←L.total_piles norm,←Finset.sum_pair ne]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => L.pile_nonnegative wp j)
  have dg : 0≤4/(L.d g:ℝ) := by positivity
  have dh : 0≤4/(L.d h:ℝ) := by positivity
  dsimp only [cap] at ni1 nj1
  nlinarith only [ni1,nj1,sum,mul_nonneg dg (sub_nonneg.mpr (L.pile_bound wp norm g)),
    mul_nonneg dh (sub_nonneg.mpr (L.pile_bound wp norm h))]

end BalancedLayout

variable {k : ℕ→ℕ} {w : ∀j,Fin (k j+2)→ℝ}

theorem group_frequency_limit (L : ∀j,BalancedLayout (w j)) (g : Fin 3)
    (hl : Tendsto (fun j => (L j).h) atTop (𝓝 (1/3))) (pl : Tendsto (fun j => (L j).P) atTop (𝓝 (1/3))) :
    Tendsto (fun j => (L j).p g) atTop (𝓝 (1/3)) := by
  by_cases z : g=0 <;> simp only [BalancedLayout.p,occupancy,z,if_true,if_false] <;> assumption

theorem group_inverse_size_limit (L : ∀j,BalancedLayout (w j)) (hk : Tendsto k atTop atTop) (g : Fin 3)
    (hl : Tendsto (fun j => (L j).h) atTop (𝓝 (1/3))) (pl : Tendsto (fun j => (L j).P) atTop (𝓝 (1/3))) :
    Tendsto (fun j => 4/((L j).d g:ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun j => ((k j+2:ℕ):ℝ)) atTop atTop := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using (tendsto_natCast_atTop_atTop.comp hk).atTop_add (tendsto_const_nhds (x:=(2:ℝ)))
  have pg := group_frequency_limit L g hl pl
  apply tendsto_const_nhds.div_atTop
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hn.eventually_gt_atTop (4*(b+1)),pg.eventually_const_lt (by norm_num : (1/4:ℝ)<1/3)] with j size prop
  rw [show (L j).p g=((L j).d g+1:ℕ)/((k j+2:ℕ):ℝ) from (L j).prob g |>.symm] at prop
  have t := (lt_div_iff₀ (by positivity : (0:ℝ)<((k j+2:ℕ):ℝ))).mp prop
  push_cast at t
  push_cast at size
  linarith

theorem group_cap_limit (L : ∀j,BalancedLayout (w j)) (hk : Tendsto k atTop atTop)
    (wp : ∀j i,0≤w j i) (norm : ∀j,∑i,w j i=1) (g : Fin 3) (tl : Tendsto (fun j => (L j).t) atTop (𝓝 0))
    (hl : Tendsto (fun j => (L j).h) atTop (𝓝 (1/3))) (pl : Tendsto (fun j => (L j).P) atTop (𝓝 (1/3))) :
    Tendsto (fun j => (L j).cap g) atTop (𝓝 0) := by
  have T := squeeze_zero (fun j => (L j).pile_nonnegative (wp j) g) (fun j => (L j).pile_bound (wp j) (norm j) g) tl
  simpa only [BalancedLayout.cap,add_zero,mul_zero] using
    ((tendsto_const_nhds (x:=(1:ℝ))).add (group_inverse_size_limit L hk g hl pl)).mul T

end
end VolumePaper.FixedEnd.PairLocal

