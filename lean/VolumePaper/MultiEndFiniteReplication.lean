import VolumePaper.MultiEndWeighted

namespace VolumePaper.MultiEnd
open Filter
open scoped Topology

/-- Replicate a frame at a fixed admissible integer multiplicity. The
residue is implemented by actual populations h and h+1. Both the
physical row-count normalization and the frame aspect have exact limits. -/
theorem finite_replication_aspect (k m r : ℕ→ℕ) (h : ℕ) (hp : 0<h) {X : ℝ}
    (X2 : 2≤X) (hX : (h:ℝ)<X) (mg : Tendsto m atTop atTop)
    (aspect : Tendsto (fun i => ((k i+m i:ℕ):ℝ)/(m i:ℝ)) atTop (𝓝 X))
    (rank : Tendsto (fun i => (r i:ℝ)/(m i:ℝ)) atTop (𝓝 1)) :
    let n (i : ℕ) := k i+m i
    let N (i : ℕ) := n i/h
    Tendsto (fun i=>(N i:ℝ)/(r i:ℝ)) atTop (𝓝 (X/(h:ℝ))) ∧
    (∀ᶠ i in atTop,r i≤N i ∧ 0<N i ∧ h≤n i/N i ∧ n i≤(h+1)*N i) ∧
    Tendsto (fun i=>(N i:ℝ)*h/((k i:ℝ)+1)) atTop (𝓝 (X/(X-1))) ∧
    ∃ C : ℝ,0<C ∧ ∀ᶠ i in atTop,(N i:ℝ)≤C*m i := by
  let n (i : ℕ) := k i+m i
  let N (i : ℕ) := n i/h
  have hg : 0<(h:ℝ) := by exact_mod_cast hp
  have mg' : Tendsto (fun i=>(m i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp mg
  have nz : ∀ᶠ i in atTop,0<(m i:ℝ) := (eventually_gt_atTop (0:ℝ)).filter_mono mg'
  have er : Tendsto (fun i : ℕ => ((n i % h:ℕ):ℝ)/(m i:ℝ)) atTop (𝓝 0) := by
    have top : Tendsto (fun i : ℕ => (h:ℝ)/(m i:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop mg'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds top
    · exact fun _=>by positivity
    · intro i
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact Nat.cast_le.mpr (Nat.mod_lt (n i) hp).le
  have ratio : Tendsto (fun i=>(N i:ℝ)/(m i:ℝ)) atTop (𝓝 (X/(h:ℝ))) := by
    have base := (aspect.sub er).div_const (h:ℝ)
    simp only [sub_zero] at base
    refine base.congr' ?_
    filter_upwards with i
    have H : (h:ℝ)*(N i:ℝ)+(n i % h:ℕ)=n i := by
      exact_mod_cast Nat.div_add_mod (n i) h
    change ((((n i:ℝ)/(m i:ℝ))-((n i%h:ℕ):ℝ)/(m i:ℝ))/(h:ℝ))=(N i:ℝ)/(m i:ℝ)
    rw [←sub_div,show (n i:ℝ)-((n i%h:ℕ):ℝ)=(h:ℝ)*(N i:ℝ) by linarith only [H]]
    field_simp
  have rn : Tendsto (fun i=>(N i:ℝ)/(r i:ℝ)) atTop (𝓝 (X/(h:ℝ))) := by
    have base := ratio.div rank (by norm_num)
    rw [div_one] at base
    apply base.congr'
    filter_upwards [nz] with i hi
    exact div_div_div_cancel_right₀ hi.ne' _ _
  have limit_gt : 1<X/(h:ℝ) := (one_lt_div hg).mpr hX
  have letN : ∀ᶠ i in atTop,(h:ℝ)≤N i := by
    have lo : 0<X/(h:ℝ)/2 := by linarith
    have f := ratio.eventually (eventually_gt_nhds (show X/(h:ℝ)/2<X/(h:ℝ) by linarith))
    have g := (eventually_ge_atTop ((h:ℝ)/(X/(h:ℝ)/2))).filter_mono mg'
    filter_upwards [f,g,nz] with i fi gi hi
    exact ((div_le_iff₀ lo).mp gi).trans (by
      linarith only [(lt_div_iff₀ hi).mp fi])
  have legal : ∀ᶠ i in atTop,r i≤N i ∧ 0<N i ∧ h≤n i/N i ∧ n i≤(h+1)*N i := by
    have g := rn.eventually (eventually_gt_nhds limit_gt)
    filter_upwards [g,letN] with i gi hi
    have hN : h≤N i := by exact_mod_cast hi
    have np := hp.trans_le hN
    have rn' : (r i:ℝ)≤N i := by
      by_contra! c
      have rp := (show (0:ℝ)≤N i by positivity).trans_lt c
      exact (not_lt_of_ge c.le) ((one_lt_div rp).mp gi)
    have H : h*N i+(n i%h)=n i := Nat.div_add_mod (n i) h
    refine ⟨by exact_mod_cast rn',np,?_,?_⟩
    · exact (Nat.le_div_iff_mul_le np).mpr (by omega)
    · rw [Nat.add_mul,one_mul]
      have rem := Nat.mod_lt (n i) hp
      omega
  have one := tendsto_const_nhds (x:=(1:ℝ)) |>.div_atTop mg'
  have den : Tendsto (fun i=>((k i:ℝ)+1)/(m i:ℝ)) atTop (𝓝 (X-1)) := by
    have M := (aspect.sub (tendsto_const_nhds (x:=(1:ℝ)))).add one
    simp only [add_zero] at M
    apply M.congr'
    filter_upwards [nz] with i hi
    change (((k i+m i:ℕ):ℝ)/(m i:ℝ)-1)+1/(m i:ℝ)=_
    rw [Nat.cast_add]
    field_simp [hi.ne']
    <;> ring
  have mulNorm : Tendsto (fun i=>(N i:ℝ)*h/((k i:ℝ)+1)) atTop (𝓝 (X/(X-1))) := by
    have combine := (ratio.mul_const (h:ℝ)).div den (by linarith : X-1≠0)
    rw [div_mul_cancel₀ _ hg.ne'] at combine
    apply combine.congr'
    filter_upwards [nz] with i hi
    change ((N i:ℝ)/(m i:ℝ))*(h:ℝ)/(((k i:ℝ)+1)/(m i:ℝ))=_
    have kp : 0<(k i:ℝ)+1 := by positivity
    field_simp [hi.ne',kp.ne'] <;> ring
  refine ⟨rn,legal,mulNorm,X/(h:ℝ)+1,by linarith,?_⟩
  have up := ratio.eventually (eventually_lt_nhds (show X/(h:ℝ)<X/(h:ℝ)+1 by linarith))
  exact (up.and nz).mono (fun _ ⟨u,z⟩=>((div_lt_iff₀ z).mp u).le)

#print axioms finite_replication_aspect
end VolumePaper.MultiEnd
