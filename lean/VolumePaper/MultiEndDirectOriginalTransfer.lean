import VolumePaper.MultiEndDirectOriginalPrice
import VolumePaper.MultiEndDirectOriginalPlan
import VolumePaper.MultiEndDirectLimitTransfer

namespace VolumePaper.MultiEnd
open Real Filter Finset VolumePaper.Model
open scoped Topology BigOperators
noncomputable section

/-- The same physical transfer applies to finite replication and to the
adaptive bounded dyadic replication used at infinite aspect. -/
theorem direct_original_transfer {k m r N h : ℕ→ℕ} {J : ℕ}
    (v : (n : ℕ)→Fin (k n+m n)→ℝ) (w : ∀n,Fin (m n)→ℝ) (vp : ∀n i,0<v n i)
    (norm : ∀n,elementary (v n) (k n+1)=elementary (v n) (k n))
    {A C M ε η g p δ τ f z : ℝ} (ap : 0<A) (cp : 0<C) (mp : 0<M) (ep : 0≤ε) (en : 0≤η)
    (gt : 1<g) (dp : 0<δ) (ds : δ<1) (tp : 0<τ) (fp : 0<f) (fg : f<aspectCoefficient g)
    (kg : Tendsto k atTop atTop) (side : ∀ᶠn in atTop,k n≤m n)
    (hard : ∀ᶠn in atTop,sqrt (k n:ℝ)*rho (v n) (k n)≤A)
    (rr : ∀n,r n≤k n) (cut : ∀ᶠn in atTop,DirectOriginalCut (r n) (v n) (w n) C M ε)
    (F : ℕ→ℝ) (plan : DirectSharpPlan k m r N h J w F g p C η)
    (below : z<(1-δ)*f*(p*(1-ε)-η-τ*directRatioCap g)) :
    ∀ᶠn in atTop,z≤sqrt (k n:ℝ)*rho (v n) (k n)/(∑j : Fin (m n),v n (j.natAdd (k n))) := by
  let S (n) := ∑j : Fin (m n),v n (j.natAdd (k n))
  let T (n) := ∑j,w n j
  let q (n) := r n-directRankMargin A M (k n)
  let K := directUniformNoise C M J
  let u (n) := 4*(g+1)*K/omissionRoot (k n)
  let k₀ := 4*J+1
  let error (n) := 2*((J:ℝ)*C/k n)+(g+1)*((k n-q n:ℕ):ℝ)*(J:ℝ)^2*(C/k n)
  let null (n) := ((k n:ℝ)-r n)*omissionRoot (k n)
  have growth := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp kg
  have rkCut := cut.mono fun n h=>And.intro h.rank h.loss
  have rk := direct_cut_rank_tendsto kg mp.le rkCut
  obtain ⟨qroom,qg,qk,sqr,loss⟩ := direct_rank_buffer kg rk ap.le mp.le
  have qr (n) : q n≤r n := Nat.sub_le _ _
  have qq (n) : q n≤k n := (qr n).trans (rr n)
  have rn := plan.legal.mono fun _ a=>a.2.1
  obtain ⟨bg,shape,cap0,rates⟩ := direct_ratio_geometry kg gt rk qk plan.ratio rn
  have kpos : 0<K := by dsimp [K,directUniformNoise];positivity
  have lost : Tendsto (fun n=>((r n-q n:ℕ):ℝ)/sqrt (q n:ℝ)) atTop (𝓝 0) := by
    apply loss.congr
    intro n
    change ((r n:ℝ)-q n)/sqrt (q n:ℝ)=((r n-q n:ℕ):ℝ)/sqrt (q n:ℝ)
    rw [Nat.cast_sub (qr n)]
  have menu := configured_direct_budget k₀ kg qg bg qr rn gt shape plan.ratio
    lost sqr rkCut fp fg tp dp kpos mp.le
  have kself : Tendsto (fun n=>(k n:ℝ)/k n) atTop (𝓝 1) := by
    apply (tendsto_const_nhds (x:=(1:ℝ))).congr'
    filter_upwards [kg.eventually_gt_atTop 0] with n pos
    exact (div_self (Nat.cast_ne_zero.mpr pos.ne')).symm
  have err := direct_reveal_error_vanishes (C:=C) (D:=g+1) (J:=J) kg qq kself qk
  have decay : Tendsto error atTop (𝓝 0) := by
    have extra : Tendsto (fun n=>(J:ℝ)*C/k n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop growth
    apply (show Tendsto (fun n=>(J:ℝ)*C/k n+((J:ℝ)*C/k n+(g+1)*((k n-q n:ℕ):ℝ)*(J:ℝ)^2*(C/k n))) atTop (𝓝 0)
      from by simpa only [add_zero] using extra.add err).congr
    intro n;dsimp only [error];ring
  have nul := (direct_rank_price_limits kg mp.le (by norm_num : (0:ℝ)<1) rkCut sqr).1
  have den := sub_pos.mpr gt
  have g0 := zero_lt_one.trans gt
  have kp := kg.eventually_gt_atTop 0
  have main : ∀ᶠn in atTop,(1-δ)*(f*sqrt (q n:ℝ))*(F n*T n-(η+error n)-τ*directRatioCap g)-
      (g/(g-1)+1)*M-null n≤x (v n) (k n) := by
    filter_upwards [cut,plan.legal,menu,rates,qroom,kp,side,hard,
      (omission_root_grows kg).eventually_gt_atTop 0,plan.ratio.eventually_const_lt gt] with
      n c l guard rate range kn cmp budget lp nr
    obtain ⟨np,rn,hp,hj,fit,_,prem,fine⟩ := l
    obtain ⟨up,_,small,ready⟩ := guard
    have upper := direct_normalized_upper (v n) (vp n) (norm n) kn ap.le budget
    have pk : 0<(k n:ℝ) := Nat.cast_pos.mpr kn
    have rkN : k n≤N n := Nat.cast_le.mp (by simpa using ((lt_div_iff₀ pk).mp nr).le)
    have counts : 4*h n≤2^k₀ := (Nat.mul_le_mul_left 4 hj).trans
      (le_trans (show 4*J≤k₀ by dsimp [k₀];omega) (Nat.le_of_lt (Nat.lt_two_pow_self)))
    exact direct_original_price (v n) (w n) (vp n) c ap.le cp mp upper kn cmp gt rn rkN rate.1 hp hj fit
      fine prem range.2.1 (qq n) (direct_minimizing_room lp range.1 rfl c.loss upper mp.le ap.le)
      lp up (mul_nonneg fp.le (sqrt_nonneg _)) dp ds tp counts (by dsimp [k₀];omega) small ready rate.2
  apply direct_fixed_loss_transfer v vp norm kg ((kp.and side).mono fun n p=>p.1.trans_le p.2)
    (S:=S) (T:=T) (B:=fun n=>(F n-1)*T n) (E:=fun n=>η+error n)
    (coeff:=fun _=>directRatioCap g) (tail:=fun _=>0) (error:=error) (null:=null)
    (sub_nonneg.mpr ds.le) fp ep en tp.le cap0 (by positivity : 0≤(g/(g-1)+1)*M)
    sqr plan.factor tendsto_const_nhds decay nul _ _ below
  · filter_upwards [cut,plan.legal] with n c l
    have E0 : 0≤error n := by dsimp [error];positivity
    have n0 : 0≤null n := mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr c.rank)) (omission_root_powers _).1
    exact ⟨c.base,l.2.2.2.2.2.1,le_rfl,E0,n0,by simpa only [sub_zero] using c.retained,
      le_rfl,le_rfl,le_rfl⟩
  · filter_upwards [main] with n bound
    rw [show T n+(F n-1)*T n=F n*T n by ring]
    exact bound

#print axioms direct_original_transfer
end
end VolumePaper.MultiEnd
