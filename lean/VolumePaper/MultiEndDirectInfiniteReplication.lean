import VolumePaper.MultiEndInfiniteReplication
import VolumePaper.MultiEndDyadicOverflow

namespace VolumePaper.MultiEnd
open Filter Finset
open scoped Topology BigOperators

/-- A bounded dyadic multiplicity fits into the physical tail eventually
when the direct aspect diverges. Choose it on the actual truncated spectrum
using its mass and antitonicity. -/
theorem direct_infinite_replication {k m r : ℕ→ℕ} (w : ∀i,Fin (m i)→ℝ)
    (rg : Tendsto r atTop atTop)
    (rr : ∀ᶠ i in atTop,r i≤k i)
    (asp : Tendsto (fun i=>((k i+m i:ℕ):ℝ)/(k i:ℝ)) atTop atTop)
    {g η M : ℝ} (g1 : 1<g) (ep : 0<η)
    (tail : ∀ᶠ i in atTop,(∀ j,0≤w i j) ∧ Antitone (w i) ∧ (∑j,w i j)≤M) :
    ∃ (N h : ℕ→ℕ) (J : ℕ),
      Tendsto (fun i=>(N i:ℝ)/(r i:ℝ)) atTop (𝓝 g) ∧
      ∀ᶠ i in atTop,0<N i ∧ r i≤N i ∧ 1≤h i ∧ h i≤J ∧ h i*N i-r i≤m i ∧
        ((h i*N i:ℕ):ℝ)*extendedTail (w i) (h i*N i-r i)≤η := by
  let N (i : ℕ) := ⌊g*(r i:ℝ)⌋₊
  have gp : 0<g := by linarith
  have rn : Tendsto (fun i=>(N i:ℝ)/(r i:ℝ)) atTop (𝓝 g) :=
    floor_growing_multiple (tendsto_natCast_atTop_atTop.comp rg) gp.le
  have rN (i : ℕ) : r i≤N i := by
    apply Nat.le_floor
    exact le_mul_of_one_le_left (by positivity) g1.le
  obtain ⟨J,jpos,menu⟩ := dyadic_tail_overflow (M:=M) ep
  have fit : ∀ᶠ i in atTop,2^J*N i≤m i := by
    have T : ∀ᶠ i in atTop,((2^J:ℕ):ℝ)*g+1<((k i+m i:ℕ):ℝ)/(k i:ℝ) :=
      asp.eventually_gt_atTop _
    filter_upwards [T,rr,rg.eventually_gt_atTop 0] with i big rk r0
    have kp : 0<(k i:ℝ) := Nat.cast_pos.mpr (r0.trans_le rk)
    have Ni : (N i:ℝ)≤g*(r i:ℝ) := Nat.floor_le (by positivity)
    have Nk : (N i:ℝ)≤g*(k i:ℝ) :=
      Ni.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr rk) gp.le)
    have bk := (lt_div_iff₀ kp).mp big
    rw [Nat.cast_add] at bk
    have bound := mul_le_mul_of_nonneg_left Nk (Nat.cast_nonneg (2^J:ℕ))
    exact_mod_cast (show ((2^J*N i:ℕ):ℝ)≤m i by rw [Nat.cast_mul]; nlinarith only [bk,bound])
  have exists_h : ∀ᶠ i in atTop, ∃ h : ℕ,0<N i ∧ r i≤N i ∧ 1≤h ∧ h≤2^J ∧
      h*N i-r i≤m i ∧ ((h*N i:ℕ):ℝ)*extendedTail (w i) (h*N i-r i)≤η := by
    filter_upwards [fit,tail,rg.eventually_gt_atTop 0] with i fm wpos ri
    have np := ri.trans_le (rN i)
    obtain ⟨j,j1,jJ,hj⟩ := menu (m i) (N i) (r i) np (rN i) (w i)
      wpos.1 wpos.2.1 wpos.2.2
    have powBound : (2:ℕ)^j≤2^J := Nat.pow_le_pow_right (by decide) jJ
    have subBound := (Nat.sub_le (2^j*N i) (r i)).trans
      ((Nat.mul_le_mul_right (N i) powBound).trans fm)
    exact ⟨2^j,np,rN i,Nat.one_le_pow _ _ (by decide),powBound,subBound,hj⟩
  classical
  let valid (i h : ℕ) := 0<N i ∧ r i≤N i ∧ 1≤h ∧ h≤2^J ∧
      h*N i-r i≤m i ∧ ((h*N i:ℕ):ℝ)*extendedTail (w i) (h*N i-r i)≤η
  let h (i : ℕ) := if p : ∃j,valid i j then Classical.choose p else 1
  refine ⟨N,h,2^J,rn,?_⟩
  filter_upwards [exists_h] with i e
  change valid i (h i)
  simp only [h,dif_pos (show ∃j,valid i j from e)]
  exact Classical.choose_spec (show ∃j,valid i j from e)

#print axioms direct_infinite_replication
end VolumePaper.MultiEnd
