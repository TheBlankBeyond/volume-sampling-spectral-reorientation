import VolumePaper.PairEndCoverReal

namespace VolumePaper.PairEnd.Cover

/-- The single sum-of-squared-masses bound generates all three inequalities
used by the validated checker, at every point of the ordered core simplex. -/
theorem make_profile {a b c t w e : ℝ} (ha : 1/3≤a ∧ a≤2/3)
    (hc : 0≤c) (hcb : c≤b) (hba : b≤a) (ht : 0≤t)
    (hw : 0≤w ∧ w≤t) (hs : a+b+c+t=1) (he : 0≤e ∧ e≤1)
    (hm : 1-a^2-b^2-c^2-w*min c w≤2*e) :
    ∃ x : Point, PhysicalProfile x e ∧ x.a=a ∧ x.t=t ∧ x.t*x.z=w ∧
      (1-x.t-x.a)*(1+x.l)/2=b ∧ (1-x.t-x.a)*(1-x.l)/2=c := by
  have hb : 0≤b := hc.trans hcb
  have ht' : t≤2/3 := by linarith [ha.1]
  have hsum : b+c=1-t-a := by linarith
  obtain ⟨l,hl,hle,hlb,hlc⟩ : ∃ l : ℝ, 0≤l ∧ l≤1 ∧
      (1-t-a)*(1+l)/2=b ∧ (1-t-a)*(1-l)/2=c := by
    by_cases h : b+c=0
    · refine ⟨0,by norm_num,by norm_num,?_,?_⟩ <;> linarith
    · have hp : 0<b+c := lt_of_le_of_ne (add_nonneg hb hc) (Ne.symm h)
      have H : (b+c)*((b-c)/(b+c))=b-c := mul_div_cancel₀ (b-c) h
      refine ⟨(b-c)/(b+c),div_nonneg (sub_nonneg.mpr hcb) hp.le,
        (div_le_one hp).2 (by linarith),?_,?_⟩ <;> rw [←hsum] <;> linarith only [H]
  obtain ⟨z,hz,hze,hzw⟩ : ∃ z : ℝ, 0≤z ∧ z≤1 ∧ t*z=w := by
    by_cases h : t=0
    · refine ⟨0,by norm_num,by norm_num,?_⟩; linarith only [h,hw.1,hw.2]
    · have hp := lt_of_le_of_ne ht (Ne.symm h)
      exact ⟨w/t,div_nonneg hw.1 ht,(div_le_one hp).2 hw.2,mul_div_cancel₀ w h⟩
  refine ⟨⟨a,t,l,z⟩,?_,rfl,rfl,hzw,hlb,hlc⟩
  refine ⟨ha,⟨ht,ht'⟩,⟨hl,hle⟩,⟨hz,hze⟩,by dsimp; linarith,hlb.le.trans hba,he,?_⟩
  dsimp only
  rw [hlb,hlc,hzw]
  refine ⟨by linarith only [hm],?_,?_⟩
  · have hb' := mul_le_mul_of_nonneg_right hba hb
    have hc' := mul_le_mul_of_nonneg_right (hcb.trans hba) hc
    nlinarith only [hm,hb',hc',congrArg (fun y : ℝ => a*y) hs]
  · have hid : a*(1-t-a)+b*c+(1-t)*t+t*(t-z*min c w)/2 =
        (1-a^2-b^2-c^2-w*min c w)/2 := by
      have heq : t=1-a-b-c := by linarith only [hs]
      have zh := congrArg (fun v : ℝ => v * min c w) hzw
      dsimp only at zh
      rw [show t*(t-z*min c w)=t*t-w*min c w by linarith only [zh],heq]
      ring
    rw [hid]
    linarith only [hm]

/-- The undivided cross comparison also holds on the zero-tail face, where
its divided strict margin cannot be multiplied by a positive tail mass. -/
theorem block_cross_closed {a b c t w e d : ℝ} (ht : 0≤t) (hw : 0≤w ∧ w≤t)
    (hs : a+b+c+t=1) (hm : 1-a^2-b^2-c^2-w*min c w≤2*e)
    (h : BlockMerits a t (1-t) w (t-w) (a*(b+c)+b*c) e d) :
    let p := 1-d*w
    3*(a*(b+c)+b*c)+2*(1-t)*p*(t-w)+p^2*(t-w)^2≤3*e*p*(1-t+p*(t-w)) := by
  rcases ht.eq_or_lt with H|H
  · have ht0 : t=0 := H.symm
    have hw0 : w=0 := by linarith only [hw.1,hw.2,ht0]
    simp only [ht0,hw0] at hm hs ⊢
    simp only [mul_zero,zero_mul,sub_zero,sub_self,pow_succ,one_mul,mul_one,add_zero] at hm hs ⊢
    have hid : 1=(a+b+c)^2 := by rw [hs]; norm_num
    nlinarith only [hm,hid]
  · exact (h.2.1 H).le

end VolumePaper.PairEnd.Cover

