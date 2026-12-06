import VolumePaper.MultiEndOmissionLocalizedCut
import VolumePaper.MultiEndOmissionRidgeScales
import VolumePaper.MultiEndOmissionLimitTransfer
import VolumePaper.MultiEndOriginalOmissionSequence
import VolumePaper.MultiEndFiniteReplication

namespace VolumePaper.MultiEnd
open Finset Real Filter VolumePaper.Model
open scoped Topology BigOperators

/-- Fixed-tolerance sharp lower coefficient on an arbitrary sequence of
positive prescribed spectra on the finite omission aspect. -/
theorem finite_omission_fixed_lower {k m : ℕ→ℕ} (v : (n : ℕ)→Fin (k n+m n)→ℝ)
    (vp : ∀n j,0<v n j) (ord : ∀n,Antitone (v n))
    (norm : ∀n,elementary (v n) (k n+1)=elementary (v n) (k n))
    {A X h δ ε z : ℝ} (ap : 0<A) (xp : 2≤X) (grow : Tendsto m atTop atTop)
    (aspect : Tendsto (fun n=>((k n+m n:ℕ):ℝ)/m n) atTop (𝓝 X))
    (side : ∀ᶠn in atTop,m n≤k n) (hard : ∀ᶠn in atTop,sqrt (m n:ℝ)*rho (v n) (k n)≤A)
    (b : ℕ) (bp : 0<b) (fit : (b:ℝ)<X)
    (hp : 0<h) (hc : h<aspectCoefficient (X/b)) (del : 0<δ) (ds : δ<1) (ep : 0<ε) (es : ε<1)
    (below : z<(X/(X-1))*((1-δ)*(1-ε)*h)) :
    ∀ᶠn in atTop,z≤sqrt (m n:ℝ)*rho (v n) (k n)/(∑j : Fin (m n),v n (j.natAdd (k n))) := by
  classical
  let S (n) := ∑j : Fin (m n),v n (j.natAdd (k n))
  let y (n) := omissionRoot (m n)
  let P (n) := originalStrongSet (v n) (y n^2)
  let r (n) := (P n).card
  let N (n) := (k n+m n)/b
  let a (n) := (N n:ℝ)*b
  obtain ⟨C,B,cp,big,cut⟩ := localized_omission_cut v vp ord norm ap ep grow side hard
  let T (n) := ∑i∈P n,min (v n i) (C/m n)
  have controls : ∀ᶠn in atTop,m n≤r n ∧ (r n:ℝ)≤m n+(1+y n^2)*B := cut.mono (fun _ h=>⟨h.2.2.1,h.2.2.2.1⟩)
  obtain ⟨ratio,nulls⟩ := omission_cut_rank_limits grow big.le controls
  have rg : Tendsto r atTop atTop := tendsto_atTop_mono' _ (controls.mono fun _ h=>h.1) grow
  obtain ⟨shape,dims,pref,K,kp,nupper⟩ := finite_replication_aspect k m r b bp xp fit grow aspect ratio
  let K' := K*((b:ℝ)+1)
  have k'p : 0<K' := mul_pos kp (by positivity)
  obtain ⟨zero,broad,loss,coeff⟩ := omission_ridge_scales grow cp k'p (controls.mono fun _ b=>b.1)
  let β := (1-ε)/(2*C)
  have βp : 0<β := div_pos (sub_pos.mpr es) (by positivity)
  have grp : 1<X/(b:ℝ) := (one_lt_div (by exact_mod_cast bp)).mpr fit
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
  have origin : ∀ᶠn in atTop,0<m n ∧ 0<N n ∧ N n≤k n+m n ∧ m n≤r n ∧
      elementary (v n) (k n+1)=elementary (v n) (k n) := by
    filter_upwards [grow.eventually_gt_atTop 0,dims,controls] with n mpos d ct
    exact ⟨mpos,d.2.1,Nat.div_le_self _ _,ct.1,norm n⟩
  have scales : ∀ᶠn in atTop,0<a n ∧ 0≤(y n^2)⁻¹ ∧ 0<K'*y n^6 ∧ K'*y n^6≤y n^7 ∧ 0<S n ∧
      (∀i∉P n,(v n i)⁻¹≤(y n^2)⁻¹) ∧ a n≤(N n:ℝ)*(((k n+m n)/N n:ℕ):ℝ) ∧
      (y n^2)⁻¹*((N n:ℝ)*(((k n+m n+N n-1)/N n:ℕ):ℝ))≤K'*y n^6 ∧ y n^7*(C/m n)≤C/y n := by
    filter_upwards [coeff,cut,dims,nupper] with n cc loc dim hN
    have np : 0<N n := dim.2.1
    have nr : 0<(N n:ℝ) := by exact_mod_cast np
    have ceil : (k n+m n+N n-1)/N n≤b+1 := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul np).mpr
      have ce := dim.2.2.2
      change k n+m n≤(b+1)*N n at ce
      rw [Nat.succ_mul]; omega
    have camp := mul_le_mul (show (N n:ℝ)≤K*m n from hN)
      (show ((((k n+m n+N n-1)/N n:ℕ)):ℝ)≤(b:ℝ)+1 by exact_mod_cast ceil)
      (Nat.cast_nonneg _) (mul_nonneg kp.le (Nat.cast_nonneg _))
    have last := cc.2.2.2.2.2
    refine ⟨mul_pos nr (by exact_mod_cast bp),inv_nonneg.mpr (sq_nonneg _),cc.2.2.1,cc.2.2.2.1,
      zero_lt_one.trans_le loc.1,loc.2.2.2.2.1,
      mul_le_mul_of_nonneg_left (by exact_mod_cast dim.2.2.1) nr.le,?_,cc.2.2.2.2.1.le⟩
    rw [←last]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sq_nonneg _))
    exact camp.trans_eq (by dsimp [K']; ring)
  have estimate := original_omission_sequence v vp P (dims.mono (fun _ h=>h.1)) grp hp hc del ds βp rg shape
    up zero broad mp eff origin scales
  apply omission_fixed_loss_transfer hp ds ep ratio pref loss nulls _ estimate below
  filter_upwards [cut,scales,coeff] with n c sc yp
  exact ⟨c.2.2.1,sc.1,(sc.2.2.1).trans_le sc.2.2.2.1,sc.2.2.1.le,c.1,c.2.2.2.2.2⟩

#print axioms finite_omission_fixed_lower
end VolumePaper.MultiEnd
