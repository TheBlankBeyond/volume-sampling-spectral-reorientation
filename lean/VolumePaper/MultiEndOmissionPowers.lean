import VolumePaper.MultiEndOriginalStrongCut
import VolumePaper.MultiEndOmissionProbabilityScales

namespace VolumePaper.MultiEnd
open Real Filter
open scoped Topology

noncomputable def omissionRoot (m : ℕ) : ℝ := sqrt (sqrt (sqrt (m:ℝ)))

theorem omission_root_powers (m : ℕ) :
    0≤omissionRoot m ∧ (omissionRoot m)^4=sqrt (m:ℝ) ∧ (omissionRoot m)^8=(m:ℝ) := by
  let b := omissionRoot m
  have p : 0≤b := sqrt_nonneg _
  have sq : b^2=sqrt (sqrt (m:ℝ)) := sq_sqrt (sqrt_nonneg _)
  have four : b^4=sqrt (m:ℝ) := by rw [show b^4=(b^2)^2 by ring,sq,sq_sqrt (sqrt_nonneg _)]
  exact ⟨p,four,by rw [show b^8=(b^4)^2 by ring,four,sq_sqrt (Nat.cast_nonneg _)]⟩

theorem omission_root_grows {m : ℕ→ℕ} (h : Tendsto m atTop atTop) :
    Tendsto (fun n=>omissionRoot (m n)) atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp h)))

/-- All rate losses from adding the strong inverse modes vanish. With
y=m^(1/8), the threshold is y², the ridge price is y⁷, and the duplicate
price is a fixed constant times y⁶. -/
theorem omission_cut_rank_limits {m r : ℕ→ℕ} (grow : Tendsto m atTop atTop) {C : ℝ} (cn : 0≤C)
    (bounds : ∀ᶠn in atTop,m n≤r n ∧ (r n:ℝ)≤m n+(1+(omissionRoot (m n))^2)*C) :
    Tendsto (fun n=>(r n:ℝ)/m n) atTop (𝓝 1) ∧
    Tendsto (fun n=>sqrt (m n:ℝ)*((r n:ℝ)-m n)/(omissionRoot (m n))^7) atTop (𝓝 0) := by
  let y (n : ℕ) := omissionRoot (m n)
  have yg := omission_root_grows grow
  have inv (j : ℕ) (pos : 0<j) : Tendsto (fun n=>(1:ℝ)/(y n)^j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop pos.ne').comp yg)
  have zero (p q : ℕ) (a : 0<p) (b : 0<q) :
      Tendsto (fun n=>C*(1/(y n)^p+1/(y n)^q)) atTop (𝓝 0) := by
    simpa using (((inv p a).add (inv q b)).const_mul C)
  have yp : ∀ᶠn in atTop,0<y n := yg.eventually_gt_atTop 0
  have count : Tendsto (fun n=>((r n:ℝ)-m n)/(m n:ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (zero 8 6 (by decide) (by decide))
    · filter_upwards [bounds] with n b
      exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr b.1)) (Nat.cast_nonneg _)
    · filter_upwards [yp,bounds] with n p b
      have exact₈ := (omission_root_powers (m n)).2.2
      change y n^8=(m n:ℝ) at exact₈
      have cap := div_le_div_of_nonneg_right (sub_le_iff_le_add'.mpr b.2) (Nat.cast_nonneg (m n) : 0≤(m n:ℝ))
      apply cap.trans_eq
      rw [←exact₈]; field_simp; ring
  constructor
  · have plus : Tendsto (fun n=>1+((r n:ℝ)-m n)/(m n:ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).add count
    apply plus.congr'
    filter_upwards [grow.eventually_gt_atTop 0] with n p
    have pos : 0<(m n:ℝ) := by exact_mod_cast p
    field_simp; ring
  · apply squeeze_zero' _ _ (zero 3 1 (by decide) (by decide))
    · filter_upwards [bounds,yp] with n b p
      exact div_nonneg (mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr b.1))) (pow_nonneg p.le _)
    · filter_upwards [bounds,yp] with n b p
      have eq := (omission_root_powers (m n)).2.1
      change y n^4=sqrt (m n:ℝ) at eq
      have low := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr b.2) (sqrt_nonneg (m n:ℝ))
      apply (div_le_div_of_nonneg_right low (pow_nonneg p.le 7)).trans_eq
      rw [←eq]; field_simp; ring

#print axioms omission_cut_rank_limits
end VolumePaper.MultiEnd
