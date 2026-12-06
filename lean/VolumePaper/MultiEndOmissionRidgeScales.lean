import VolumePaper.MultiEndOmissionPowers

namespace VolumePaper.MultiEnd
open Real Filter
open scoped Topology

theorem omission_ridge_scales {m r : ℕ→ℕ} (grow : Tendsto m atTop atTop)
    {C K : ℝ} (cp : 0<C) (kp : 0<K) (large : ∀ᶠn in atTop,m n≤r n) :
    let y := fun n=>omissionRoot (m n)
    Tendsto (fun n=>C/y n) atTop (𝓝 0) ∧ Tendsto (fun n=>(C/y n)*sqrt (r n)) atTop atTop ∧
      Tendsto (fun n=>(K*y n^6)/y n^7) atTop (𝓝 0) ∧
      ∀ᶠn in atTop,0<y n ∧ 0<(m n:ℝ) ∧ 0<K*y n^6 ∧ K*y n^6≤y n^7 ∧
        y n^7*(C/m n)=C/y n ∧ (y n^2)⁻¹*(K*m n)=K*y n^6 := by
  let y (n) := omissionRoot (m n)
  have yg := omission_root_grows grow
  have yp : ∀ᶠn in atTop,0<y n := yg.eventually_gt_atTop 0
  have decay : Tendsto (fun n=>C/y n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop yg
  refine ⟨decay,?_,?_,?_⟩
  · have target : Tendsto (fun n=>C*(y n)^3) atTop atTop :=
      ((tendsto_pow_atTop (by decide : 3≠0)).comp yg).const_mul_atTop cp
    apply tendsto_atTop_mono' _ _ target
    filter_upwards [yp,large] with n pos b
    have sq := (omission_root_powers (m n)).2.1
    change y n^4=sqrt (m n:ℝ) at sq
    calc C*y n^3 = (C/y n)*sqrt (m n) := by rw [←sq]; field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.cast_le.mpr b)) (div_pos cp pos).le
  · apply (show Tendsto (fun n=>K/y n) atTop (𝓝 0) from tendsto_const_nhds.div_atTop yg).congr'
    filter_upwards [yp] with n pos
    change K/y n=K*y n^6/y n^7
    field_simp
  · filter_upwards [yp,yg.eventually_ge_atTop K,grow.eventually_gt_atTop 0] with n pos hi pn
    have mpos : 0<(m n:ℝ) := by exact_mod_cast pn
    have eq := (omission_root_powers (m n)).2.2
    change y n^8=(m n:ℝ) at eq
    change K≤y n at hi
    change 0<y n ∧ 0<(m n:ℝ) ∧ 0<K*y n^6 ∧ K*y n^6≤y n^7 ∧ y n^7*(C/m n)=C/y n ∧
      (y n^2)⁻¹*(K*m n)=K*y n^6
    refine ⟨pos,mpos,mul_pos kp (pow_pos pos _),?_,?_,?_⟩
    · simpa only [pow_succ (y n) 6,mul_comm (y n^6)] using mul_le_mul_of_nonneg_right hi (pow_nonneg pos.le 6)
    · rw [←eq]; field_simp <;> ring
    · rw [←eq]; field_simp <;> ring

#print axioms omission_ridge_scales
end VolumePaper.MultiEnd
