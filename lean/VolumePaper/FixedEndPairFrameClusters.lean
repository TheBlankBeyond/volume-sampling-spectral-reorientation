import VolumePaper.FixedEndPairFramePhases

namespace VolumePaper.FixedEnd.PairLocal
open VolumePlanar VolumePaper.Model Finset Real Filter
open scoped Real BigOperators Topology
noncomputable section

/-- For each angular aperture strictly above 120 degrees, all sufficiently
large actual planar frames meeting the balanced integer guarantee admit
three original anchors of that aperture. The centered physical phases
retain the pointwise nonnegative-slack inequality at the original G. -/
theorem near_optimal_frame_clusters (T : ℝ) (hT : 2*π/3<T) (hπ : T<π) :
    ∀ᶠ n : ℕ in atTop,∀ (U : RMat n 2),Parseval U → ∀ (G : ℝ),
      1+PairEnd.occupancyRoot ((doubleCount n:ℝ)/(n:ℝ)) ((singletonCount n:ℝ)/(n:ℝ))≤G →
      (n:ℝ)*G≤basisCost U → ∀i₀ : Fin n,
      let t := fun i => (n:ℝ)*lev (U · 0) (U · 1) i/2
      ∃ (φ : Fin n→ℝ) (i₁ i₂ : Fin n),φ i₀=0 ∧ (∀i,0≤φ i ∧ φ i≤2*π) ∧
        (∀i,0<t i) ∧ (∑i,t i*cos (φ i))=0 ∧ (∑i,t i*sin (φ i))=0 ∧
        (∀ i j,G*(1-cos (φ i-φ j))≤1/(t i)+1/(t j)) ∧
        (2*π-2*T≤φ i₁ ∧ φ i₁≤T) ∧ (2*π-2*T≤φ i₂-φ i₁ ∧ φ i₂-φ i₁≤T) ∧
        (2*π-2*T≤2*π-φ i₂ ∧ 2*π-φ i₂≤T) ∧
        ∀i,φ i≤3*T-2*π ∨ 2*π-φ i≤3*T-2*π ∨ |φ i-φ i₁|≤3*T-2*π ∨ |φ i-φ i₂|≤3*T-2*π := by
  let τ (n : ℕ) := 1-Real.sqrt (4/(n:ℝ))
  let g (n : ℕ) := 4/3-4/(3*(n:ℝ)^2)
  have small : Tendsto (fun n : ℕ => (4:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x:=(4:ℝ))).div_atTop tendsto_natCast_atTop_atTop
  have τl : Tendsto τ atTop (𝓝 1) := by
    simpa only [Real.sqrt_zero,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub (small.sqrt)
  have small' := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have gl : Tendsto g atTop (𝓝 (4/3)) := by
    have v := (tendsto_const_nhds (x:=(4/3:ℝ))).sub (((small.mul small').div_const 3))
    convert v using 2
    · rename_i n
      dsimp [g]; by_cases hz : n=0
      · simp [hz]
      · field_simp [Nat.cast_ne_zero.mpr hz] <;> ring
    · norm_num
  have rate : Tendsto (fun n => 1-2/(g n*τ n)) atTop (𝓝 (-(1/2))) := by
    convert (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=(2:ℝ))).div (gl.mul τl) (by norm_num)) using 1 <;> norm_num
  have cosT : cos T< -(1/2) := by
    have q := Real.strictAntiOn_cos (a:=2*π/3) (b:=T) ⟨by positivity,by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos],hπ.le⟩ hT
    rwa [show 2*π/3=π-π/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three] at q
  filter_upwards [eventually_ge_atTop 4,τl.eventually_const_lt (by norm_num : (0:ℝ)<1),
    gl.eventually_const_lt (by norm_num : (0:ℝ)<4/3),rate.eventually_const_lt cosT] with n hn τp gp cosB
  intro U hU G low bound i₀
  let t := fun i => (n:ℝ)*lev (U · 0) (U · 1) i/2
  have V := (physical_leverage_concentration hn U hU G low bound).2
  have lower i : τ n≤t i := by
    have a := Real.sqrt_le_sqrt (V i)
    rw [Real.sqrt_sq_eq_abs] at a
    change |t i-1|≤Real.sqrt (4/(n:ℝ)) at a
    dsimp [τ]
    linarith only [(abs_le.mp a).1]
  have gG : g n≤G := by
    dsimp [g]
    linarith only [(balanced_frame_deficit hn).2,low]
  obtain ⟨φ,a,r,C,S,sl,dc⟩ := frame_phase_bound U hU i₀ G (τ n) (gp.trans_le gG) τp lower bound
  have dots i j : cos T≤cos (φ i-φ j) := by
    have divs : 2/(G*τ n)≤2/(g n*τ n) := div_le_div_of_nonneg_left (by norm_num)
      (mul_pos gp τp) (mul_le_mul_of_nonneg_right gG τp.le)
    linarith only [cosB,divs,dc i j]
  letI : Nonempty (Fin n) := ⟨i₀⟩
  have tp i : 0<t i := τp.trans_le (lower i)
  obtain ⟨i₁,i₂,x,y,z,q⟩ := PairEnd.centered_planar_clusters φ t tp C S i₀ a r T
    (by linarith [Real.pi_pos]) hπ dots
  exact ⟨φ,i₁,i₂,a,r,tp,C,S,sl,x,y,z,q⟩

end
end VolumePaper.FixedEnd.PairLocal

