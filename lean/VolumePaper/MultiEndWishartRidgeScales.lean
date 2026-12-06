import VolumePaper.MultiEndWishartRounding

namespace VolumePaper.MultiEnd
open Real Filter
open scoped Topology

noncomputable def ridgeAugmentSize (r : ℕ) (z : ℝ) : ℕ :=
  ⌈sqrt (sqrt z+z)*sqrt (r:ℝ)⌉₊+256

theorem ridge_augment_scales {r : ℕ→ℕ} (grow : Tendsto r atTop atTop)
    {z H : ℕ→ℝ} {h : ℝ} (zero : Tendsto z atTop (𝓝 0)) (Hlim : Tendsto H atTop (𝓝 h)) :
    let k := fun n=>ridgeAugmentSize (r n) (z n)
    let A := fun n=>sqrt (sqrt (z n)+z n)
    let X := fun n=>sqrt (r n:ℝ)
    Tendsto (fun n=>(k n:ℝ)/X n) atTop (𝓝 0) ∧
      (∀ᶠn in atTop,64*(A n*H n)≤1) ∧
      Tendsto (fun n=>2/X n+(1+sqrt (z n))*H n+
        (1/X n+2*((1+sqrt (z n))*H n))*(4*A n*H n)) atTop (𝓝 h) := by
  classical
  let k := fun n=>ridgeAugmentSize (r n) (z n)
  let A := fun n=>sqrt (sqrt (z n)+z n)
  let X := fun n=>sqrt (r n:ℝ)
  change Tendsto (fun n=>(k n:ℝ)/X n) _ _ ∧ _ ∧ _
  have xgrow : Tendsto X atTop atTop := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp grow)
  have xp := xgrow.eventually_gt_atTop 0
  have wl : Tendsto (fun n=>sqrt (z n)) atTop (𝓝 0) := by simpa using zero.sqrt
  have al : Tendsto A atTop (𝓝 0) := by simpa [A] using (wl.add zero).sqrt
  have inv (c : ℝ) : Tendsto (fun n=>c/X n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop xgrow
  have ub : ∀ᶠn in atTop,(k n:ℝ)/X n≤A n+257/X n := by
    filter_upwards [xp] with n pos
    dsimp only [k,ridgeAugmentSize]
    rw [Nat.cast_add]
    have ceil := Nat.ceil_lt_add_one (mul_nonneg (sqrt_nonneg _) pos.le : 0≤A n*X n)
    apply (div_le_iff₀ pos).mpr
    rw [add_mul,div_mul_cancel₀ _ pos.ne']
    norm_num
    linarith only [ceil]
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using al.add (inv 257))
    (Eventually.of_forall (fun n=>div_nonneg (Nat.cast_nonneg _) (sqrt_nonneg _))) ub,?_,?_⟩
  · have l : Tendsto (fun n=>64*(A n*H n)) atTop (𝓝 0) := by simpa using (al.mul Hlim).const_mul 64
    exact (l.eventually_lt_const (by norm_num : (0:ℝ)<1)).mono (fun _ v=>v.le)
  · have main := ((tendsto_const_nhds (x:=(1:ℝ))).add wl).mul Hlim
    have cross := ((inv 1).add (main.const_mul 2)).mul ((al.const_mul 4).mul Hlim)
    simpa [X,A] using ((inv 2).add main).add cross

#print axioms ridge_augment_scales
end VolumePaper.MultiEnd
