import VolumePaper.MultiEndWishartRidgeComparison
import VolumePaper.MultiEndWishartRidgeScales
import VolumePaper.MultiEndWishartHardEdge

namespace VolumePaper.MultiEnd
open Filter Matrix Real MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

theorem ridge_size_controls {r : ℕ} {z H : ℝ} (rp : 0<r) (zp : 0<z) (hp : 0≤H)
    (few : 64*(sqrt (sqrt z+z)*H)≤1) :
    let X := sqrt (r:ℝ)
    let w := sqrt z
    let A := sqrt (w+z)
    let k := ridgeAugmentSize r z
    256≤k ∧ 64*((w+z)*(H*X))≤(k:ℝ) ∧
      augmentedTraceBudget w z (H*X) k≤
        (2/X+(1+w)*H+(1/X+2*((1+w)*H))*(4*A*H))*X := by
  let X := sqrt (r:ℝ)
  let w := sqrt z
  let A := sqrt (w+z)
  let k := ridgeAugmentSize r z
  change 256≤k ∧ _ ∧ _
  have xp : 0<X := sqrt_pos.mpr (by exact_mod_cast rp)
  have wp : 0<w := sqrt_pos.mpr zp
  have ap : 0<A := sqrt_pos.mpr (add_pos wp zp)
  have az : A^2=w+z := sq_sqrt (add_pos wp zp).le
  have wz : z/w=w := (div_eq_iff wp.ne').mpr (by simpa [w] using (mul_self_sqrt zp.le).symm)
  have kn : 256≤k := by dsimp [k,ridgeAugmentSize]; omega
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have low : A*X≤k := by
    dsimp only [k,ridgeAugmentSize]
    rw [Nat.cast_add]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right (by positivity))
  have weak : 64*((w+z)*(H*X))≤(k:ℝ) := by
    rw [←az]
    calc
      _ = (64*(A*H))*(A*X) := by ring
      _ ≤ 1*(A*X) := mul_le_mul_of_nonneg_right few (mul_pos ap xp).le
      _ ≤ _ := by simpa using low
  have ratio : 4*((w+z)*(H*X))/(k:ℝ)≤4*A*H := by
    apply (div_le_iff₀ kp).mpr
    rw [←az]
    calc
      _ = (4*A*H)*(A*X) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)
  refine ⟨kn,weak,?_⟩
  change augmentedTraceBudget w z (H*X) k≤_
  rw [augmentedTraceBudget,wz]
  have cost := mul_le_mul_of_nonneg_left ratio (by positivity : 0≤1+2*((1+w)*(H*X)))
  change 2+(1+w)*(H*X)+(1+2*((1+w)*(H*X)))*(4*((w+z)*(H*X))/k)≤
    (2/X+(1+w)*H+(1/X+2*((1+w)*H))*(4*A*H))*X
  apply (add_le_add_right cost _).trans_eq
  field_simp

/-- Gaussian inverse-trace hard-edge rate, robust under all vanishing
nonnegative scalar ridges and sub-square-root rectangular excess. -/
theorem gaussian_ridge_inverse_trace_hard_edge {r s : ℕ→ℕ} (grow : Tendsto r atTop atTop)
    (ex : Tendsto (fun n=>(s n:ℝ)/sqrt (r n)) atTop (𝓝 0)) {z H : ℕ→ℝ} {h b : ℝ}
    (zn : ∀ᶠn in atTop,0≤z n) (zero : Tendsto z atTop (𝓝 0)) (hp : 0<h)
    (hl : Tendsto H atTop (𝓝 h)) (slack : -27/(64*h^2)<b) :
    ∀ᶠn in atTop, standardArray (s n+r n) (r n) (smallRidgeTrace (s n+r n) (r n) (z n) (H n*sqrt (r n)))≤
      ENNReal.ofReal (exp ((r n:ℝ)*b)) := by
  let X := fun n=>sqrt (r n:ℝ)
  let A := fun n=>sqrt (sqrt (z n)+z n)
  let H' := fun n=>2/X n+(1+sqrt (z n))*H n+
    (1/X n+2*((1+sqrt (z n))*H n))*(4*A n*H n)
  let k := fun n=>ridgeAugmentSize (r n) (z n)
  obtain ⟨small,few,lim⟩ := ridge_augment_scales grow zero hl
  obtain ⟨b',left,right⟩ := exists_between slack
  have ex' : Tendsto (fun n=>((s n+k n:ℕ):ℝ)/X n) atTop (𝓝 0) := by
    simpa [Nat.cast_add,add_div,X,k] using ex.add small
  have aug := gaussian_inverse_trace_hard_edge (s:=fun n=>s n+k n) grow ex' hp lim left
  have plain := gaussian_inverse_trace_hard_edge grow ex hp hl slack
  have R := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow
  have xgrow : Tendsto X atTop atTop := Real.tendsto_sqrt_atTop.comp R
  have lost : Tendsto (fun n=>(2*(k n:ℝ)+log 2)/(r n:ℝ)) atTop (𝓝 0) := by
    have a : Tendsto (fun n=>((k n:ℝ)/X n)/X n) atTop (𝓝 0) := small.div_atTop xgrow
    have c : Tendsto (fun n=>log 2/(r n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop R
    have result := (a.const_mul 2).add c
    simp only [mul_zero,add_zero] at result
    apply result.congr'
    filter_upwards [grow.eventually_gt_atTop 0] with n pos
    have x : (X n)^2=(r n:ℝ) := sq_sqrt (Nat.cast_nonneg _)
    have xp : 0<X n := sqrt_pos.mpr (by exact_mod_cast pos)
    rw [←x]
    field_simp
  filter_upwards [zn,aug,plain,few,hl.eventually_const_lt hp,grow.eventually_gt_atTop 0,
    lost.eventually_lt_const (sub_pos.mpr right)] with n nneg bound raw f pos nr pay
  change standardArray (s n+r n) (r n) (smallRidgeTrace _ _ (z n) (H n*X n))≤_
  rcases eq_or_lt_of_le nneg with ze|positive
  · simpa only [←ze,smallRidgeTrace,zero_smul,add_zero,smallRawTrace,X] using raw
  · obtain ⟨large,norm,cap⟩ := ridge_size_controls nr positive pos.le f
    let e : Fin (s n+r n)⊕Fin (k n)≃Fin (s n+k n+r n) := finSumFinEquiv.trans (finCongr (by omega))
    have comp := gaussian_ridge_augmentation_comparison (r:=r n) e (sqrt_pos.mpr positive) positive large norm
    have upper := comp.trans ((measure_mono (show smallRawTrace (s n+k n+r n) (r n) _⊆smallRawTrace _ _ (H' n*X n) by
      intro Z hz
      change (Zᵀ*Z)⁻¹.trace≤_ at hz ⊢
      exact hz.trans cap)).trans bound)
    have scal : (r n:ℝ)*b'≤ -2*(k n:ℝ)-log 2+(r n:ℝ)*b := by
      have p : 0<(r n:ℝ) := by exact_mod_cast nr
      have v := (div_lt_iff₀ p).mp pay
      linarith only [v]
    have E : exp ((r n:ℝ)*b')≤exp (-2*(k n:ℝ))/2*exp ((r n:ℝ)*b) := by
      apply (exp_le_exp.mpr scal).trans_eq
      rw [exp_add,exp_sub,exp_log (by norm_num : (0:ℝ)<2)]
    apply (ENNReal.mul_le_mul_iff_right (by positivity : ENNReal.ofReal (exp (-2*(k n:ℝ))/2) ≠ 0) ENNReal.ofReal_ne_top).mp
    apply upper.trans
    rw [←ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal E

#print axioms gaussian_ridge_inverse_trace_hard_edge
end VolumePaper.MultiEnd
