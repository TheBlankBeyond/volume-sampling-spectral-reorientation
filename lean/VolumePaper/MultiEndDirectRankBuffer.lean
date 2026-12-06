import VolumePaper.MultiEndOmissionPowers
import VolumePaper.MultiEndWishartRounding

namespace VolumePaper.MultiEnd
open Filter Real
open scoped Topology
noncomputable section

def directRankMargin (A M : ℝ) (k : ℕ) : ℕ :=
  ⌈2*(1+omissionRoot k)*M+8*A*sqrt (k:ℝ)/omissionRoot k⌉₊

theorem direct_rank_margin_limit {k : ℕ→ℕ} (kg : Tendsto k atTop atTop)
    {A M : ℝ} (A0 : 0≤A) (M0 : 0≤M) :
    Tendsto (fun i=>(directRankMargin A M (k i):ℝ)/sqrt (k i:ℝ)) atTop (𝓝 0) := by
  let L (i : ℕ) := omissionRoot (k i)
  have lg := omission_root_grows kg
  have sqrtg := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp kg)
  have d (p : ℕ) (pp : 0<p) : Tendsto (fun i=>1/(L i)^p) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop pp.ne').comp lg)
  let cut (i : ℕ) := 2*(1+L i)*M+8*A*sqrt (k i:ℝ)/L i
  apply ceil_over_growing_scale (f:=cut) sqrtg
  · exact Eventually.of_forall (fun i=>by
      have L0 : 0≤L i := (omission_root_powers (k i)).1
      dsimp only [cut]
      positivity)
  · have t1 := ((d 4 (by decide)).add (d 3 (by decide))).const_mul (2*M)
    have t2 := (d 1 (by decide)).const_mul (8*A)
    have t := t1.add t2
    simp only [one_mul,mul_zero,add_zero,pow_one] at t
    apply t.congr'
    filter_upwards [lg.eventually_gt_atTop 0] with i lp
    have s := (omission_root_powers (k i)).2.1
    change L i^4=sqrt (k i:ℝ) at s
    change 2*M*(1/L i^4+1/L i^3)+8*A*(1/L i)=cut i/sqrt (k i:ℝ)
    dsimp only [cut]
    rw [←s]
    field_simp [lp.ne'] <;> ring

theorem direct_rank_buffer {k r : ℕ→ℕ} (kg : Tendsto k atTop atTop)
    (rk : Tendsto (fun i=>(r i:ℝ)/(k i:ℝ)) atTop (𝓝 1))
    {A M : ℝ} (A0 : 0≤A) (M0 : 0≤M) :
    let a (i : ℕ) := directRankMargin A M (k i)
    let q (i : ℕ) := r i-a i
    (∀ᶠi in atTop,a i≤r i ∧ 0<q i ∧
      2*(1+omissionRoot (k i))*M+8*A*sqrt (k i:ℝ)/omissionRoot (k i)≤a i) ∧
    Tendsto q atTop atTop ∧ Tendsto (fun i=>(q i:ℝ)/(k i:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun i=>sqrt (q i:ℝ)/sqrt (k i:ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun i=>((r i:ℝ)-q i)/sqrt (q i:ℝ)) atTop (𝓝 0) := by
  let a (i : ℕ) := directRankMargin A M (k i)
  let q (i : ℕ) := r i-a i
  have ak := direct_rank_margin_limit kg A0 M0
  have inv := inverse_sqrt_dimension kg
  have small : Tendsto (fun i=>(a i:ℝ)/(k i:ℝ)) atTop (𝓝 0) := by
    have d := ak.mul inv
    rw [zero_mul] at d
    apply d.congr'
    filter_upwards [kg.eventually_gt_atTop 0] with i kp
    have p : 0<(k i:ℝ) := Nat.cast_pos.mpr kp
    have s : 0<sqrt (k i:ℝ) := sqrt_pos.mpr p
    change (a i:ℝ)/sqrt (k i:ℝ)*(1/sqrt (k i:ℝ))=_
    rw [div_mul_div_comm,mul_one,Real.mul_self_sqrt p.le]
  have room : ∀ᶠi in atTop,a i<r i := by
    filter_upwards [small.eventually (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num)),
      rk.eventually (eventually_gt_nhds (show (1:ℝ)/2<1 by norm_num)),kg.eventually_gt_atTop 0]
      with i ai ri ki
    have p : 0<(k i:ℝ) := Nat.cast_pos.mpr ki
    exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right p).mp (ai.trans ri))
  have ratio : Tendsto (fun i=>(q i:ℝ)/(k i:ℝ)) atTop (𝓝 1) := by
    have f := rk.sub small
    rw [sub_zero] at f
    apply f.congr'
    filter_upwards [room] with i hi
    change (r i:ℝ)/(k i:ℝ)-(a i:ℝ)/(k i:ℝ)=(q i:ℝ)/(k i:ℝ)
    rw [←sub_div,show (q i:ℝ)=(r i:ℝ)-(a i:ℝ) from Nat.cast_sub hi.le]
  have qg : Tendsto q atTop atTop := tendsto_atTop.mpr (fun n=>by
    filter_upwards [ratio.eventually (eventually_gt_nhds (show (1:ℝ)/2<1 by norm_num)),
      kg.eventually_ge_atTop (2*n+1)] with i ai ki
    have p : 0<(k i:ℝ) := Nat.cast_pos.mpr (by omega)
    have hop := (lt_div_iff₀ p).mp ai
    have N : ((2*n+1:ℕ):ℝ)≤k i := Nat.cast_le.mpr ki
    push_cast at N
    exact Nat.cast_le.mp (by linarith only [hop,N] : (n:ℝ)≤q i))
  have sr : Tendsto (fun i=>sqrt (q i:ℝ)/sqrt (k i:ℝ)) atTop (𝓝 1) := by
    simpa only [sqrt_div (Nat.cast_nonneg _),sqrt_one] using ratio.sqrt
  refine ⟨room.mono (fun i r=>⟨r.le,Nat.sub_pos_of_lt r,Nat.le_ceil _⟩),qg,ratio,sr,?_⟩
  have loss := ak.div sr one_ne_zero
  simp only [zero_div] at loss
  apply loss.congr'
  filter_upwards [room,kg.eventually_gt_atTop 0] with i h kp
  have p : 0<sqrt (k i:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr kp)
  change (a i:ℝ)/sqrt (k i:ℝ)/(sqrt (q i:ℝ)/sqrt (k i:ℝ))=_
  rw [div_div_div_cancel_right₀ p.ne']
  have e : (q i:ℝ)=(r i:ℝ)-(a i:ℝ) := Nat.cast_sub h.le
  congr 1
  linarith only [e]

theorem direct_buffer_aspect {k r q N : ℕ→ℕ} {g : ℝ}
    (rg : Tendsto r atTop atTop) (kg : Tendsto k atTop atTop)
    (a : Tendsto (fun i=>(N i:ℝ)/(r i:ℝ)) atTop (𝓝 g))
    (r1 : Tendsto (fun i=>(r i:ℝ)/(k i:ℝ)) atTop (𝓝 1))
    (q1 : Tendsto (fun i=>(q i:ℝ)/(k i:ℝ)) atTop (𝓝 1)) :
    Tendsto (fun i=>(N i:ℝ)/(q i:ℝ)) atTop (𝓝 g) := by
  have U := (a.mul r1).div q1 one_ne_zero
  simp only [mul_one,div_one] at U
  apply U.congr'
  filter_upwards [kg.eventually_gt_atTop 0,rg.eventually_gt_atTop 0] with i k0 r0
  have k' : 0<(k i:ℝ) := Nat.cast_pos.mpr k0
  have r' : 0<(r i:ℝ) := Nat.cast_pos.mpr r0
  change ((N i:ℝ)/(r i:ℝ)*((r i:ℝ)/(k i:ℝ)))/((q i:ℝ)/(k i:ℝ))=_
  rw [←mul_div_assoc,div_mul_cancel₀ _ r'.ne',div_div_div_cancel_right₀ k'.ne']

theorem direct_rank_price_limits {k r q : ℕ→ℕ} (kg : Tendsto k atTop atTop)
    {D K : ℝ} (D0 : 0≤D) (Kp : 0<K)
    (cut : ∀ᶠ i in atTop,r i≤k i ∧ (k i:ℝ)-r i≤(1+omissionRoot (k i))*D)
    (ratio : Tendsto (fun i=>sqrt (q i:ℝ)/sqrt (k i:ℝ)) atTop (𝓝 1)) :
    Tendsto (fun i=>((k i:ℝ)-r i)*omissionRoot (k i)/sqrt (k i:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun i=>K/omissionRoot (k i)*sqrt (q i:ℝ)) atTop atTop := by
  let L (i : ℕ) := omissionRoot (k i)
  have Lg := omission_root_grows kg
  have powg {j : ℕ} (j0 : 0<j) : Tendsto (fun i=>L i^j) atTop atTop :=
    (tendsto_pow_atTop j0.ne').comp Lg
  have iv (j : ℕ) (j0 : 0<j) : Tendsto (fun i=>1/L i^j) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (powg j0)
  constructor
  · have up := ((iv 3 (by decide)).add (iv 2 (by decide))).const_mul D
    simp only [add_zero,mul_zero] at up
    apply squeeze_zero' _ _ up
    · exact cut.mono (fun i h=>by
        change 0≤((k i:ℝ)-r i)*L i/sqrt (k i:ℝ)
        exact div_nonneg (mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h.1))
          (omission_root_powers (k i)).1) (sqrt_nonneg _))
    · filter_upwards [cut,Lg.eventually_gt_atTop 0] with i h l
      have s := (omission_root_powers (k i)).2.1
      change L i^4=sqrt (k i:ℝ) at s
      have H := mul_le_mul_of_nonneg_right h.2 l.le
      change ((k i:ℝ)-r i)*L i/sqrt (k i:ℝ)≤D*(1/L i^3+1/L i^2)
      rw [←s]
      refine (div_le_div_of_nonneg_right H (pow_nonneg l.le 4)).trans_eq ?_
      change (1+L i)*D*L i/L i^4=_
      field_simp [l.ne'] <;> ring
  · have rate : Tendsto (fun i=>K/2*L i^3) atTop atTop :=
      (powg (show 0<(3:ℕ) by decide)).const_mul_atTop (by positivity)
    apply tendsto_atTop_mono' _ _ rate
    filter_upwards [Lg.eventually_gt_atTop 0,
      ratio.eventually (eventually_gt_nhds (show (1:ℝ)/2<1 by norm_num))] with i l r
    have s := (omission_root_powers (k i)).2.1
    change L i^4=sqrt (k i:ℝ) at s
    have sz : 0<sqrt (k i:ℝ) := s ▸ pow_pos l 4
    have low := mul_le_mul_of_nonneg_left ((lt_div_iff₀ sz).mp r).le (div_nonneg Kp.le l.le)
    refine le_trans ?_ low
    change K/2*L i^3≤K/L i*(1/2*sqrt (k i:ℝ))
    rw [←s]
    apply le_of_eq
    field_simp [l.ne'] <;> ring

#print axioms direct_rank_margin_limit
#print axioms direct_rank_buffer
#print axioms direct_rank_price_limits

end
end VolumePaper.MultiEnd
