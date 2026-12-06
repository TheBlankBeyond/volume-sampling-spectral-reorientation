import VolumePaper.MultiEndWishartRounding
import VolumePaper.MultiEndFiniteReplication

namespace VolumePaper.MultiEnd
open Filter
open scoped Topology
noncomputable section

/-- On a diverging aspect, only O(m) distinct row labels are needed.
The population-scaled count retains asymptotically all original rows. -/
theorem infinite_replication_aspect (k m r : ℕ→ℕ) {g : ℝ} (g1 : 1<g)
    (mg : Tendsto m atTop atTop) (above : ∀ᶠ i in atTop,m i≤r i)
    (aspect : Tendsto (fun i=>((k i+m i:ℕ):ℝ)/(m i:ℝ)) atTop atTop)
    (rank : Tendsto (fun i=>(r i:ℝ)/(m i:ℝ)) atTop (𝓝 1)) :
    let n (i : ℕ) := k i+m i
    let N (i : ℕ) := ⌊g*(r i:ℝ)⌋₊
    let a (i : ℕ) := N i*(1+(n i-N i)/N i)
    Tendsto (fun i=>(N i:ℝ)/(r i:ℝ)) atTop (𝓝 g) ∧
    (∀ᶠ i in atTop,0<N i ∧ r i≤N i ∧ N i<n i) ∧
    Tendsto (fun i=>(a i:ℝ)/((k i:ℝ)+1)) atTop (𝓝 1) ∧
    ∃ C : ℝ,0<C ∧ ∀ᶠ i in atTop,(N i:ℝ)≤C*m i := by
  let n (i : ℕ) := k i+m i
  let N (i : ℕ) := ⌊g*(r i:ℝ)⌋₊
  let a (i : ℕ) := N i*(1+(n i-N i)/N i)
  have g0 : 0<g := by linarith
  have rg : Tendsto r atTop atTop := tendsto_atTop_mono' _ above mg
  have ng : Tendsto n atTop atTop := tendsto_atTop_mono (fun i=>Nat.le_add_left (m i) (k i)) mg
  have mg' : Tendsto (fun i=>(m i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp mg
  have ng' : Tendsto (fun i=>(n i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ng
  have rn : Tendsto (fun i=>(N i:ℝ)/(r i:ℝ)) atTop (𝓝 g) :=
    floor_growing_multiple (tendsto_natCast_atTop_atTop.comp rg) g0.le
  have mn : Tendsto (fun i=>(N i:ℝ)/(m i:ℝ)) atTop (𝓝 g) := by
    have prod := rn.mul rank
    rw [mul_one] at prod
    apply prod.congr'
    filter_upwards [rg.eventually_gt_atTop 0] with i ri
    have ri' : 0<(r i:ℝ) := by exact_mod_cast ri
    change (N i:ℝ)/(r i:ℝ)*((r i:ℝ)/(m i:ℝ))=_
    rw [←mul_div_assoc,div_mul_cancel₀ _ ri'.ne']
  have nearUp := mn.eventually (eventually_lt_nhds (show g<g+1 by linarith))
  have legal : ∀ᶠ i in atTop,0<N i ∧ r i≤N i ∧ N i<n i := by
    filter_upwards [nearUp,aspect.eventually_gt_atTop (g+1),rg.eventually_gt_atTop 0,
      mg'.eventually_gt_atTop 0] with i u v rp mp
    have lo : r i≤N i := by
      apply Nat.le_floor
      exact le_mul_of_one_le_left (by positivity) g1.le
    have lt : (N i:ℝ)<n i := (div_lt_div_iff_of_pos_right mp).mp (u.trans v)
    exact ⟨rp.trans_le lo,lo,by exact_mod_cast lt⟩
  have smallM : Tendsto (fun i=>(m i:ℝ)/(n i:ℝ)) atTop (𝓝 0) := by
    apply (tendsto_const_nhds (x:=(1:ℝ))).div_atTop aspect |>.congr'
    filter_upwards [mg'.eventually_gt_atTop 0,ng'.eventually_gt_atTop 0] with i mp np
    change 1/((n i:ℝ)/(m i:ℝ))=(m i:ℝ)/(n i:ℝ)
    rw [one_div,inv_div]
  have smallN : Tendsto (fun i : ℕ=>(N i:ℝ)/(n i:ℝ)) atTop (𝓝 0) := by
    have prod := mn.mul smallM
    rw [mul_zero] at prod
    apply prod.congr'
    filter_upwards [mg'.eventually_gt_atTop 0] with i mp
    change (N i:ℝ)/(m i:ℝ)*((m i:ℝ)/(n i:ℝ))=_
    rw [←mul_div_assoc,div_mul_cancel₀ _ mp.ne']
  have simple : ∀ i, n i-N i≤n i := fun _=>Nat.sub_le _ _
  have err (i : ℕ) (proof : 0<N i ∧ r i≤N i ∧ N i<n i) :
      (a i:ℝ)≤n i ∧ (n i:ℝ)-(N i:ℝ)≤a i := by
    have mod_lt := Nat.mod_lt (n i-N i) proof.1
    have count : a i+((n i-N i)%N i)=n i := by
      dsimp only [a]
      rw [Nat.mul_add,Nat.mul_one,add_assoc,Nat.div_add_mod,Nat.add_sub_of_le proof.2.2.le]
    exact ⟨by exact_mod_cast (show a i≤n i by omega),
      sub_le_iff_le_add.mpr (by exact_mod_cast (show n i≤a i+N i by omega))⟩
  have population : Tendsto (fun i=>(a i:ℝ)/(n i:ℝ)) atTop (𝓝 1) := by
    have base := (tendsto_const_nhds (x:=(1:ℝ))).sub smallN
    rw [sub_zero] at base
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' base tendsto_const_nhds
    · filter_upwards [legal,ng'.eventually_gt_atTop 0] with i h p
      change 1-(N i:ℝ)/(n i:ℝ)≤_
      rw [←div_self p.ne',←sub_div]
      exact div_le_div_of_nonneg_right (err i h).2 p.le
    · filter_upwards [legal,ng'.eventually_gt_atTop 0] with i h p
      exact (div_le_one p).mpr (err i h).1
  have kin : Tendsto (fun i=>((k i:ℝ)+1)/(n i:ℝ)) atTop (𝓝 1) := by
    have one : Tendsto (fun i => 1/(n i:ℝ)) atTop (𝓝 (0:ℝ)) := tendsto_const_nhds.div_atTop ng'
    have base := ((tendsto_const_nhds (x:=(1:ℝ))).sub smallM).add one
    rw [sub_zero,add_zero] at base
    apply base.congr'
    filter_upwards [ng'.eventually_gt_atTop 0] with i p
    change (1-(m i:ℝ)/(n i:ℝ))+1/(n i:ℝ)=_
    have ni : ((n i:ℕ):ℝ)=(k i:ℝ)+(m i:ℝ) := by dsimp [n];push_cast;rfl
    field_simp [p.ne']
    linarith only [ni]
  have pseq : Tendsto (fun i=>(a i:ℝ)/((k i:ℝ)+1)) atTop (𝓝 1) := by
    have q := population.div kin (by norm_num)
    simp only [div_one] at q
    apply q.congr'
    filter_upwards [ng'.eventually_gt_atTop 0] with i p
    exact div_div_div_cancel_right₀ p.ne' _ _
  exact ⟨rn,legal,pseq,g+1,by linarith,
    (nearUp.and (mg'.eventually_gt_atTop 0)).mono (fun i ⟨h,lo⟩=>((div_lt_iff₀ lo).mp h).le)⟩

#print axioms infinite_replication_aspect
end
end VolumePaper.MultiEnd
