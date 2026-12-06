import VolumePaper.MultiEndDirectSharpCut
import VolumePaper.MultiEndFiniteReplication

namespace VolumePaper.MultiEnd
open Filter Finset
open scoped BigOperators Topology

theorem direct_cut_rank_tendsto {k r : ℕ→ℕ} (kg : Tendsto k atTop atTop)
    {M : ℝ} (M0 : 0≤M)
    (cut : ∀ᶠ i in atTop,r i≤k i ∧ (k i:ℝ)-r i≤(1+omissionRoot (k i))*M) :
    Tendsto (fun i=>(r i:ℝ)/(k i:ℝ)) atTop (𝓝 1) := by
  let y (i : ℕ) := omissionRoot (k i)
  have yp := omission_root_grows kg
  have dy (s : ℕ) (s0 : 0<s) : Tendsto (fun i=>1/(y i)^s) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop s0.ne').comp yp)
  have cap : Tendsto (fun i=>M*(1/(y i)^8+1/(y i)^7)) atTop (𝓝 0) := by
    simpa using ((dy 8 (by decide)).add (dy 7 (by decide))).const_mul M
  have vanish : Tendsto (fun i=>((k i:ℝ)-r i)/(k i:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ cap
    · exact cut.mono (fun _ h=>div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.1)) (by positivity))
    · filter_upwards [cut,yp.eventually_gt_atTop 0] with i h p
      have H := (omission_root_powers (k i)).2.2
      change y i^8=(k i:ℝ) at H
      refine (div_le_div_of_nonneg_right h.2 (by positivity)).trans_eq ?_
      rw [←H]
      change (1+y i)*M/(y i)^8=_
      field_simp [p.ne'] <;> ring
  have v := (tendsto_const_nhds (x:=(1:ℝ))).sub vanish
  rw [sub_zero] at v
  apply v.congr'
  filter_upwards [kg.eventually_gt_atTop 0] with i p
  have p' : 0<(k i:ℝ) := Nat.cast_pos.mpr p
  change 1-((k i:ℝ)-r i)/(k i:ℝ)=_
  field_simp [p'.ne']
  <;> ring

theorem direct_finite_replication {k m r : ℕ→ℕ} (kg : Tendsto k atTop atTop)
    {X : ℝ} (X2 : 2≤X) (h : ℕ) (hp : 0<h) (hX : (h:ℝ)<X)
    (aspect : Tendsto (fun i=>((k i+m i:ℕ):ℝ)/(k i:ℝ)) atTop (𝓝 X))
    (rank : Tendsto (fun i=>(r i:ℝ)/(k i:ℝ)) atTop (𝓝 1))
    (rr : ∀ᶠ i in atTop,r i≤k i) :
    let N (i : ℕ) := (r i+m i)/h
    Tendsto (fun i=>(N i:ℝ)/(r i:ℝ)) atTop (𝓝 (X/(h:ℝ))) ∧
    (∀ᶠ i in atTop,r i≤N i ∧ 0<N i ∧ r i≤h*N i ∧ h*N i-r i≤m i ∧
      m i-(h*N i-r i)<h) ∧
    Tendsto (fun i=>(N i:ℝ)/(k i:ℝ)) atTop (𝓝 (X/(h:ℝ))) := by
  let N (i : ℕ) := (r i+m i)/h
  have rg : Tendsto r atTop atTop := tendsto_atTop.mpr (fun a => by
    have near := rank.eventually (eventually_gt_nhds (show (1:ℝ)/2<1 by norm_num))
    filter_upwards [near,kg.eventually_ge_atTop (2*a+1)] with i near big
    have kp : 0<(k i:ℝ) := Nat.cast_pos.mpr (by omega)
    have b := (lt_div_iff₀ kp).mp near
    have l : (2*a+1:ℕ)≤k i := big
    have L : ((2*a+1:ℕ):ℝ)≤k i := Nat.cast_le.mpr l
    push_cast at L
    exact Nat.cast_le.mp (by linarith only [b,L] : (a:ℝ)≤r i))
  have sum : Tendsto (fun i=>((m i+r i:ℕ):ℝ)/(r i:ℝ)) atTop (𝓝 X) := by
    have q := ((aspect.sub (tendsto_const_nhds (x:=(1:ℝ)))).add rank).div rank (by norm_num)
    rw [sub_add_cancel,div_one] at q
    apply q.congr'
    filter_upwards [kg.eventually_gt_atTop 0,rg.eventually_gt_atTop 0] with i kp rp
    have kp' : 0<(k i:ℝ) := Nat.cast_pos.mpr kp
    have rp' : 0<(r i:ℝ) := Nat.cast_pos.mpr rp
    change ((((k i+m i:ℕ):ℝ)/(k i:ℝ))-1+(r i:ℝ)/(k i:ℝ))/((r i:ℝ)/(k i:ℝ))=_
    push_cast
    field_simp [kp'.ne',rp'.ne']
    <;> ring
  have ⟨low,legal,_,_⟩ := finite_replication_aspect m r r h hp X2 hX rg sum
    (by
      apply tendsto_const_nhds.congr'
      filter_upwards [rg.eventually_gt_atTop 0] with i p
      exact (div_self (Nat.cast_ne_zero.mpr p.ne')).symm)
  have RN : Tendsto (fun i=>(N i:ℝ)/(r i:ℝ)) atTop (𝓝 (X/(h:ℝ))) := by
    simpa only [N,Nat.add_comm] using low
  refine ⟨RN,?_,?_⟩
  · filter_upwards [legal] with i l
    have a : r i≤N i ∧ 0<N i := by simpa only [N,Nat.add_comm] using And.intro l.1 l.2.1
    have e : h*N i+(r i+m i)%h=r i+m i := Nat.div_add_mod (r i+m i) h
    have b : r i≤h*N i := a.1.trans (Nat.le_mul_of_pos_left _ hp)
    have t := Nat.mod_lt (r i+m i) hp
    change r i≤N i ∧ 0<N i ∧ r i≤h*N i ∧ h*N i-r i≤m i ∧ m i-(h*N i-r i)<h
    exact ⟨a.1,a.2,b,by omega,by omega⟩
  · have l := RN.mul rank
    rw [mul_one] at l
    apply l.congr'
    filter_upwards [rg.eventually_gt_atTop 0] with i p
    have p' : 0<(r i:ℝ) := Nat.cast_pos.mpr p
    change (N i:ℝ)/(r i:ℝ)*((r i:ℝ)/(k i:ℝ))=_
    rw [←mul_div_assoc,div_mul_cancel₀ _ p'.ne']

#print axioms direct_cut_rank_tendsto
#print axioms direct_finite_replication
end VolumePaper.MultiEnd
