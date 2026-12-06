import VolumePaper.MultiEndWishartNormalizedCertificate
import VolumePaper.MultiEndWishartBandFeasibility

namespace VolumePaper.MultiEnd
open Filter Finset Real MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

noncomputable def truncatedBandLimit (θ K α β g : ℝ) :=
  -(θ*(β-α))*(((2-(2+g*K)*exp (-(g*K)))/g)/(1-α))+(β-α)*(2*θ^2/((1-β)^3*g^4))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A genuine microscopic large-deviation bound for every fixed finite
family of disjoint geometric intervals, all sub-square-root rectangular
excesses and all convergent threshold sequences. -/
theorem gaussian_asymptotic_profile {r s : ℕ→ℕ} (grow : Tendsto r atTop atTop)
    (ex : Tendsto (fun n=>(s n:ℝ)/sqrt (r n)) atTop (𝓝 0))
    {H : ℕ→ℝ} {h θ K : ℝ} (hl : Tendsto H atTop (𝓝 h)) (tn : 0≤θ) (kn : 0≤K)
    (α β g : ι→ℝ) (fit : ∀c,0≤α c ∧ α c<β c ∧ β c<1) (gp : ∀c,0<g c)
    (dis : ∀c v,c≠v→β c≤α v ∨ β v≤α c) {z : ℝ}
    (cap : θ*h+∑c,truncatedBandLimit θ K (α c) (β c) (g c)<z) :
    ∀ᶠn in atTop,standardArray (s n+r n) (r n) (smallRawTrace (s n+r n) (r n) (H n*sqrt (r n)))≤
      ENNReal.ofReal (exp ((r n:ℝ)*z)) := by
  let a (n : ℕ) (c : ι) := bandCut (α c) (r n)
  let b (n : ℕ) (c : ι) := bandCut (β c) (r n)
  let L (n : ℕ) := profileLength K (r n)
  let p (n : ℕ) (c : ι) := profileCeiling θ (g c) (β c) (r n)
  let term (n : ℕ) (c : ι) := geometricProfileExponent θ (g c) (1/sqrt (r n))
      ((a n c:ℝ)/r n) ((b n c:ℝ)/r n) ((L n:ℝ)/sqrt (r n)) ((s n:ℝ)/sqrt (r n)) ((p n c:ℝ)/sqrt (r n))
  have tlim (c : ι) : Tendsto (fun n=>term n c) atTop (𝓝 (truncatedBandLimit θ K (α c) (β c) (g c))) := by
    have bn := (fit c).1.trans (fit c).2.1.le
    exact geometric_profile_limit (gp c) ((fit c).2.1.trans (fit c).2.2) (fit c).2.2 (inverse_sqrt_dimension grow)
      (band_cut_limit grow (fit c).1) (band_cut_limit grow bn) (profile_length_limit grow kn) ex
      (profile_ceiling_limit grow tn (gp c) bn (fit c).2.2)
  have full := ((tendsto_const_nhds (x:=θ)).mul hl).add (tendsto_finset_sum univ (fun c _=>tlim c))
  have uniform := (Filter.eventually_all).mpr (fun c=>rounded_band_feasible grow ex (fit c).1 (fit c).2.1 (fit c).2.2 kn (gp c) tn)
  filter_upwards [full.eventually_lt_const cap,uniform,grow.eventually_gt_atTop 0] with n cost good rp
  have dj (c v : ι) (ne : c≠v) : b n c≤a n v ∨ b n v≤a n c := by
    rcases dis c v ne with f|f
    · exact Or.inl (band_cut_monotone f _)
    · exact Or.inr (band_cut_monotone f _)
  have bound := gaussian_normalized_interval_bound (s:=s n) rp (a n) (b n) (fun _=>L n) (p n) g (H n) θ tn dj
    (fun c=>⟨(good c).1,(good c).2.1⟩) (fun c=>⟨gp c,(good c).2.2.1⟩)
    (fun c=>(good c).2.2.2.1) (fun c=>chosen_moment_covers (θ:=θ) (β:=β c) rp (gp c)) (fun c=>(good c).2.2.2.2)
  exact bound.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left cost.le (Nat.cast_nonneg _))))

#print axioms gaussian_asymptotic_profile
end VolumePaper.MultiEnd

