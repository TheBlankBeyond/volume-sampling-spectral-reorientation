import VolumePaper.FixedEndPairGroupedStrict
import VolumePaper.FixedEndPairBalancedHead
import VolumePaper.FixedEndPairBalancedNoise

namespace VolumePaper.FixedEnd.PairLocal
open Matrix Finset Filter VolumePaper.Model VolumePaper.PairTail VolumePaper.PairEnd
open scoped Topology BigOperators
noncomputable section

/-- Pointwise strict comparison on any sequence of original positive
inverse spectra converging to the two balanced spikes. The groups have
arbitrary balanced-adjacent sizes and use all of the original tail. -/
theorem balanced_sequence_strict {k : ℕ→ℕ} (hk : Tendsto k atTop atTop)
    (w : ∀j,Fin (k j+2)→ℝ) (wp : ∀j i,0<w j i) (norm : ∀j,∑i,w j i=1)
    (L : ∀j,BalancedLayout (w j)) (hl : Tendsto (fun j => (L j).h) atTop (𝓝 (1/3)))
    (pl : Tendsto (fun j => (L j).P) atTop (𝓝 (1/3))) (ul : Tendsto (fun j => (L j).u) atTop (𝓝 (1/2)))
    (vl : Tendsto (fun j => (L j).v) atTop (𝓝 (1/2))) (tp : ∀ᶠ j in atTop,0<(L j).t)
    (ct : Tendsto (fun j => (L j).c/(L j).t) atTop (𝓝 0)) (el : Tendsto (fun j => elementary (w j) 2) atTop (𝓝 (1/4))) :
    ∀ᶠ j in atTop,((k j+2:ℕ):ℝ)*(L j).θ/((k j:ℝ)+1)<rho (fun i => (w j i)⁻¹) (k j) := by
  obtain ⟨H,valid,diag,minors⟩ := balanced_head_sequence L wp norm hl pl ul vl
  obtain ⟨_,sl,tl⟩ := head_layout_limits L (fun j i => (wp j i).le) norm ul vl
  let D (j : ℕ) := (H j).K (L j)
  let e (j : ℕ) := elementary (w j) 2
  have θl := balanced_theta_limit L hl pl
  have props (g : Fin 3) := group_frequency_limit L g hl pl
  have sizes (g : Fin 3) := group_inverse_size_limit L hk g hl pl
  have small (g : Fin 3) := group_cap_limit L hk (fun j i => (wp j i).le) norm g tl hl pl
  have finite : ∀ᶠ j in atTop,∀g : Fin 3,
      1/4≤D j g g ∧ D j g g≤1/2 ∧ 1/16≤e j*(L j).p g ∧ (L j).cap g≤1/100 := by
    apply Filter.eventually_all.mpr
    intro g
    filter_upwards [(diag g).eventually_const_lt (by norm_num : (1/4:ℝ)<1/3),
      (diag g).eventually_lt_const (by norm_num : (1/3:ℝ)<1/2),
      (el.mul (props g)).eventually_const_lt (by norm_num : (1/16:ℝ)<(1/4)*(1/3)),
      (small g).eventually_lt_const (by norm_num : (0:ℝ)<1/100)] with j a b c d
    exact ⟨a.le,b.le,c.le,d.le⟩
  let B (g h : Fin 3) (j : ℕ) := (L j).p g*D j h h+(L j).p h*D j g g
  have crossed (g h : Fin 3) (ne : g≠h) : ∀ᶠ j in atTop,∀ ni nj : ℝ,0≤ni → 0≤nj →
      ni≤(L j).cap g → nj≤(L j).cap h →
        (L j).θ*(twoMinor (D j) g h+D j h h*ni+D j g g*nj+ni*nj)<
          e j*(B g h j+(L j).p h*ni+(L j).p g*nj) := by
    have bl : Tendsto (B g h) atTop (𝓝 (2/9)) := by
      convert ((props g).mul (diag h)).add ((props h).mul (diag g)) using 1 <;> norm_num
    let δ j := 4/((L j).d g:ℝ)+4/((L j).d h:ℝ)
    have dl : Tendsto δ atTop (𝓝 0) := by simpa only [add_zero] using (sizes g).add (sizes h)
    have inputs : ∀ᶠ j in atTop,(L j).s+(L j).t=1 ∧ 0<(L j).t ∧ (L j).e0+(L j).s*(L j).t≤e j ∧
        0≤B g h j ∧ 0<twoMinor (D j) g h ∧ B g h j=(H j).V*twoMinor (D j) g h ∧
        (L j).s*(L j).θ-3*(L j).c≤(L j).e0*(H j).V := by
      filter_upwards [valid,tp,bl.eventually_const_lt (by norm_num : (0:ℝ)<2/9)] with j good tpos bg
      have cost := good.2.2.2.2.2.2.1 g h ne
      exact ⟨by simp [BalancedLayout.t],tpos,(L j).reserve_elementary (fun i => (wp j i).le) (norm j),bg.le,
        cost.1,cost.2,good.2.2.2.2.2.2.2⟩
    have sharp := eventual_cross_noise inputs sl tl el bl (minors g h ne) θl (diag g) (diag h)
      (props g) (props h) ct dl
    filter_upwards [sharp] with j J
    intro ni nj ni0 nj0 ni1 nj1
    exact J ni nj ni0 nj0 ((L j).cross_pile_bound (fun i => (wp j i).le) (norm j) g h ne ni1 nj1)
  have allCross : ∀ᶠ j in atTop,∀g h : Fin 3,g≠h → ∀ ni nj : ℝ,0≤ni → 0≤nj →
      ni≤(L j).cap g → nj≤(L j).cap h →
        (L j).θ*(twoMinor (D j) g h+D j h h*ni+D j g g*nj+ni*nj)<
          e j*(B g h j+(L j).p h*ni+(L j).p g*nj) := by
    apply Filter.eventually_all.mpr; intro g; apply Filter.eventually_all.mpr; intro h
    by_cases ne : g=h
    · exact .of_forall (fun _ bad => (bad ne).elim)
    · exact (crossed g h ne).mono (fun j H _ => H)
  filter_upwards [valid,finite,allCross,θl.eventually_const_lt (by norm_num : (0:ℝ)<2/3),
    θl.eventually_lt_const (by norm_num : (2/3:ℝ)<1)] with j good F C θ0 θ1
  let A := L j
  apply grouped_inverse_strict A.d A.rows A.axes (w j) (wp j) (norm j) A.sort (H j).Q good.1 A.θ θ0.le θ1.le
  · intro g
    simpa only [A.prob g] using F g
  · intro g h ne ni nj ni0 nj0 ni1 nj1
    have fit := C g h ne ni nj ni0 nj0 ni1 nj1
    simpa only [A.prob g,A.prob h] using fit

end
end VolumePaper.FixedEnd.PairLocal

