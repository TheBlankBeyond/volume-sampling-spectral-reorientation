import VolumePaper.MultiEndDirectFiniteScales

namespace VolumePaper.MultiEnd
open Real Filter
open scoped Topology

theorem growing_nat_of_positive_ratio {k b : ℕ→ℕ} {g : ℝ} (kg : Tendsto k atTop atTop)
    (gp : 0<g) (ratio : Tendsto (fun n=>(b n:ℝ)/k n) atTop (𝓝 g)) : Tendsto b atTop atTop := by
  apply tendsto_atTop.mpr; intro z
  have kr := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp kg
  have hi := kr.eventually_ge_atTop ((z:ℝ)/(g/2))
  filter_upwards [hi,ratio.eventually_const_lt (by linarith : g/2<g),kg.eventually_gt_atTop 0] with n bound p pos
  have a := (div_le_iff₀ (by positivity : 0<g/2)).mp bound
  change (z:ℝ)≤(k n:ℝ)*(g/2) at a
  have c := (lt_div_iff₀ (Nat.cast_pos.mpr pos)).mp p
  exact Nat.cast_le.mp (by linarith only [a,c] : (z:ℝ)≤b n)

noncomputable def directRatioCap (g : ℝ) := g/(g-1)+g+2

/-- At a fixed test aspect, all noise and clipping multipliers are
uniformly bounded even when the original problem has diverging aspect. -/
theorem direct_ratio_geometry {k r q N : ℕ→ℕ} (kg : Tendsto k atTop atTop)
    {g : ℝ} (gt : 1<g) (rk : Tendsto (fun n=>(r n:ℝ)/k n) atTop (𝓝 1))
    (qk : Tendsto (fun n=>(q n:ℝ)/k n) atTop (𝓝 1))
    (nk : Tendsto (fun n=>(N n:ℝ)/k n) atTop (𝓝 g))
    (leg : ∀ᶠn in atTop,r n≤N n) :
    Tendsto (fun n=>N n-r n) atTop atTop ∧
    Tendsto (fun n=>(N n:ℝ)/q n) atTop (𝓝 g) ∧
    0≤directRatioCap g ∧ ∀ᶠn in atTop,0<N n-r n ∧
      (N n:ℝ)/(N n-r n:ℕ)+(N n:ℝ)/q n≤directRatioCap g ∧ (N n:ℝ)/q n≤g+1 ∧
      (N n:ℝ)/(N n-r n:ℕ)≤g/(g-1)+1 := by
  have diff : Tendsto (fun n=>((N n-r n:ℕ):ℝ)/k n) atTop (𝓝 (g-1)) := by
    apply (nk.sub rk).congr'
    filter_upwards [leg] with n le; rw [Nat.cast_sub le,sub_div]
  have bg := growing_nat_of_positive_ratio kg (sub_pos.mpr gt) diff
  have bn : Tendsto (fun n=>(N n:ℝ)/(N n-r n:ℕ)) atTop (𝓝 (g/(g-1))) := by
    apply (nk.div diff (sub_pos.mpr gt).ne').congr'
    filter_upwards [kg.eventually_gt_atTop 0,bg.eventually_gt_atTop 0] with n p z
    change ((N n:ℝ)/k n)/(((N n-r n:ℕ):ℝ)/k n)=_
    field_simp
  have qg := growing_nat_of_positive_ratio kg zero_lt_one qk
  have qn : Tendsto (fun n=>(N n:ℝ)/q n) atTop (𝓝 g) := by
    apply (show Tendsto (fun n=>((N n:ℝ)/k n)/((q n:ℝ)/k n)) atTop (𝓝 g) from by simpa using nk.div qk one_ne_zero).congr'
    filter_upwards [kg.eventually_gt_atTop 0,qg.eventually_gt_atTop 0] with n p z
    field_simp
  refine ⟨bg,qn,?_,?_⟩
  · dsimp only [directRatioCap]
    have gn := zero_lt_one.trans gt
    have den := sub_pos.mpr gt
    positivity
  filter_upwards [bg.eventually_gt_atTop 0,bn.eventually_lt_const (by linarith : g/(g-1)<g/(g-1)+1),
    qn.eventually_lt_const (by linarith : g<g+1)] with n pos l b
  exact ⟨pos,by dsimp only [directRatioCap]; linarith only [l,b],b.le,l.le⟩

theorem direct_reveal_error_vanishes {k r q : ℕ→ℕ} (kg : Tendsto k atTop atTop)
    {C D J : ℝ} (qr : ∀n,q n≤r n)
    (rk : Tendsto (fun n=>(r n:ℝ)/k n) atTop (𝓝 1))
    (qk : Tendsto (fun n=>(q n:ℝ)/k n) atTop (𝓝 1)) :
    Tendsto (fun n=>J*C/k n + D*((r n-q n:ℕ):ℝ)*J^2*(C/k n)) atTop (𝓝 0) := by
  have drop : Tendsto (fun n=>(r n:ℝ)/k n-(q n:ℝ)/k n) atTop (𝓝 0) := by simpa using rk.sub qk
  have a : Tendsto (fun n=>J*C/(k n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp kg)
  have tot := a.add (drop.const_mul (D*J^2*C))
  rw [mul_zero,add_zero] at tot
  apply tot.congr
  intro n; rw [Nat.cast_sub (qr n)]; ring

#print axioms direct_ratio_geometry
#print axioms direct_reveal_error_vanishes
end VolumePaper.MultiEnd
