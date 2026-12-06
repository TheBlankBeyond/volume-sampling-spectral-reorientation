import VolumePaper.MultiEndFlatOmissionSequence
import VolumePaper.MultiEndOriginalWeakMass
import VolumePaper.MultiEndOmissionLocalizedCut
import VolumePaper.MultiEndOmissionRidgeScales
import VolumePaper.MultiEndOmissionLimitTransfer
import VolumePaper.MultiEndInfiniteReplication

namespace VolumePaper.MultiEnd
open Finset Real Filter VolumePaper.Model
open scoped Topology BigOperators

/-- Arbitrary original omission spectra at unbounded aspect retain every
coefficient below f(g) for each fixed g greater than one. -/
theorem infinite_omission_fixed_lower {k m : ℕ→ℕ} (v : (n : ℕ)→Fin (k n+m n)→ℝ)
    (vp : ∀n j,0<v n j) (ord : ∀n,Antitone (v n))
    (norm : ∀n,elementary (v n) (k n+1)=elementary (v n) (k n))
    {A g h δ ε z : ℝ} (ap : 0<A) (gt : 1<g) (grow : Tendsto m atTop atTop)
    (aspect : Tendsto (fun n=>((k n+m n:ℕ):ℝ)/m n) atTop atTop)
    (side : ∀ᶠn in atTop,m n≤k n) (hard : ∀ᶠn in atTop,sqrt (m n:ℝ)*rho (v n) (k n)≤A)
    (hp : 0<h) (hc : h<aspectCoefficient g) (del : 0<δ) (ds : δ<1) (ep : 0<ε) (es : ε<1)
    (below : z<(1-δ)*(1-ε)*h) :
    ∀ᶠn in atTop,z≤sqrt (m n:ℝ)*rho (v n) (k n)/(∑j : Fin (m n),v n (j.natAdd (k n))) := by
  classical
  let S (n) := ∑j : Fin (m n),v n (j.natAdd (k n))
  let y (n) := omissionRoot (m n)
  let P (n) := originalStrongSet (v n) (y n^2)
  let r (n) := (P n).card
  let N (n) := ⌊g*(r n:ℝ)⌋₊
  let a (n) : ℝ := ((N n*(1+(k n+m n-N n)/N n):ℕ):ℝ)
  obtain ⟨C,B,cp,big,cut⟩ := localized_omission_cut v vp ord norm ap ep grow side hard
  let T (n) := ∑i∈P n,min (v n i) (C/m n)
  have controls : ∀ᶠn in atTop,m n≤r n ∧ (r n:ℝ)≤m n+(1+y n^2)*B := cut.mono (fun _ h=>⟨h.2.2.1,h.2.2.2.1⟩)
  obtain ⟨ratio,nulls⟩ := omission_cut_rank_limits grow big.le controls
  have rg : Tendsto r atTop atTop := tendsto_atTop_mono' _ (controls.mono fun _ h=>h.1) grow
  obtain ⟨shape,dims,pref,K,kp,nupper⟩ := infinite_replication_aspect k m r gt grow
    (controls.mono fun _ h=>h.1) aspect ratio
  let K' := 3*K+4*B
  have k'p : 0<K' := by dsimp [K']; positivity
  obtain ⟨zero,broad,loss,coeff⟩ := omission_ridge_scales grow cp k'p (controls.mono fun _ b=>b.1)
  let β := (1-ε)/(2*C)
  have βp : 0<β := div_pos (sub_pos.mpr es) (by positivity)
  have eff : ∀ᶠn in atTop,β*(r n:ℝ)≤T n/(C/m n) := by
    filter_upwards [cut,ratio.eventually_lt_const (by norm_num : (1:ℝ)<2),coeff] with n info ratio₂ sc
    have mp := sc.2.1
    have rsmall := (div_lt_iff₀ mp).mp ratio₂
    have rem : 1-ε≤T n := (sub_le_sub_right info.1 _).trans info.2.2.2.2.2
    have fac := mul_le_mul_of_nonneg_left rsmall.le (sub_pos.mpr es).le
    have mult := mul_le_mul_of_nonneg_right rem mp.le
    change (1-ε)/(2*C)*(r n:ℝ)≤T n/(C/m n)
    field_simp
    nlinarith only [fac,mult]
  have up : ∀ᶠn in atTop,0<C/y n := coeff.mono (fun _ h=>div_pos cp h.1)
  have mp : ∀ᶠn in atTop,0<C/(m n:ℝ) := by filter_upwards [coeff] with n h; exact div_pos cp h.2.1
  have yg := omission_root_grows grow
  have y2 := (tendsto_pow_atTop (by decide : 2≠0)).comp yg
  have origin : ∀ᶠn in atTop,0<m n ∧ 0<N n ∧ N n<k n+m n ∧ m n≤r n ∧
      elementary (v n) (k n+1)=elementary (v n) (k n) := by
    filter_upwards [grow.eventually_gt_atTop 0,dims,controls] with n mpos d ct
    exact ⟨mpos,d.1,d.2.2,ct.1,norm n⟩
  have scales : ∀ᶠn in atTop,0<a n ∧ 0≤(y n^2)⁻¹ ∧ 0<K'*y n^6 ∧ K'*y n^6≤y n^7 ∧ 0<S n ∧
      (∀i∉P n,(v n i)⁻¹≤(y n^2)⁻¹) ∧ (∑i∈(P n)ᶜ,(v n i)⁻¹)≤2*B ∧
      a n≤(N n:ℝ)*(((k n+m n-N n)/N n+1:ℕ):ℝ) ∧
      (N n:ℝ)*(y n^2)⁻¹+2*(2*B+N n*(y n^2)⁻¹)≤K'*y n^6 ∧ y n^7*(C/m n)≤C/y n := by
    filter_upwards [coeff,cut,dims,nupper,side,grow.eventually_gt_atTop 0,
      yg.eventually_ge_atTop 1,y2.eventually_ge_atTop B] with n cc loc dim upper sk pm yhigh yB
    have np : 0<N n := dim.1
    have nr : 0<(N n:ℝ) := by exact_mod_cast np
    have one : 1≤y n := yhigh
    have p6 : 1≤y n^6 := one_le_pow₀ one
    have p2 : 1≤y n^2 := one_le_pow₀ one
    have bs : S n≤y n^2 := loc.2.1.trans yB
    have sumweak := original_weak_inverse_total (pm.trans_le sk) pm (v n) (vp n) (ord n) (norm n) p2 bs
    have yp := cc.1
    have h8 := (omission_root_powers (m n)).2.2
    change (y n)^8=(m n:ℝ) at h8
    have small : (N n:ℝ)*(y n^2)⁻¹≤K*y n^6 := by
      calc _≤(K*m n)*(y n^2)⁻¹ := mul_le_mul_of_nonneg_right upper (inv_nonneg.mpr (sq_nonneg _))
           _=_ := by rw [←h8]; field_simp <;> ring
    have b6 := mul_le_mul_of_nonneg_left p6 big.le
    have pop : a n=(N n:ℝ)*(((k n+m n-N n)/N n+1:ℕ):ℝ) := by simp [a,Nat.add_comm]
    refine ⟨by rw [pop]; positivity,inv_nonneg.mpr (sq_nonneg _),cc.2.2.1,cc.2.2.2.1,
      zero_lt_one.trans_le loc.1,loc.2.2.2.2.1,sumweak.trans (mul_le_mul_of_nonneg_left loc.2.1 (by norm_num)),
      pop.le,?_,cc.2.2.2.2.1.le⟩
    dsimp only [K']
    nlinarith only [small,b6]
  have estimate := original_flat_omission_sequence v vp P (dims.mono (fun _ h=>h.2.1)) gt hp hc del ds βp rg shape
    up zero broad mp eff origin scales
  have loss' : Tendsto (fun n=>2*(K'*y n^6)/y n^7) atTop (𝓝 0) := by
    simpa only [mul_div_assoc,mul_zero] using loss.const_mul 2
  apply omission_fixed_loss_transfer hp ds ep ratio pref loss' nulls _ estimate (by simpa using below)
  filter_upwards [cut,scales] with n c sc
  exact ⟨c.2.2.1,sc.1,(sc.2.2.1).trans_le sc.2.2.2.1,by positivity,c.1,c.2.2.2.2.2⟩

#print axioms infinite_omission_fixed_lower
end VolumePaper.MultiEnd
