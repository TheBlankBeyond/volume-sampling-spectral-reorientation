import VolumePaper.MultiEndAspectSubsequences
import VolumePaper.MultiEndSharpUnweighted

namespace VolumePaper.MultiEnd
open Filter Finset VolumePaper.Model
open scoped Topology BigOperators
noncomputable section

def physicalAspect (k m : ℕ→ℕ) (i : ℕ) : ℝ :=
  ((k i+m i:ℕ):ℝ)/((min (k i) (m i):ℕ):ℝ)

def scaledTailRatio {k m : ℕ→ℕ} (v : ∀ i,Fin (k i+m i)→ℝ) (i : ℕ) : ℝ :=
  Real.sqrt ((min (k i) (m i):ℕ):ℝ)*rho (v i) (k i) /
    (∑j : Fin (m i),v i (j.natAdd (k i)))

/-- Exact positive-spectrum input of the bounded-performance weighted
clause. The hypotheses are stable when taking an actual subsequence. -/
structure WeightedSpectrumData (k m : ℕ→ℕ) (v : ∀ i,Fin (k i+m i)→ℝ) (A : ℝ) : Prop where
  positive : ∀i j,0<v i j
  ordered : ∀i,Antitone (v i)
  normalized : ∀i,elementary (v i) (k i+1)=elementary (v i) (k i)
  count : Tendsto (fun i=>min (k i) (m i)) atTop atTop
  budget : ∀ᶠ i in atTop,Real.sqrt ((min (k i) (m i):ℕ):ℝ)*rho (v i) (k i)≤A

theorem WeightedSpectrumData.subseq {k m : ℕ→ℕ} {v : ∀ i,Fin (k i+m i)→ℝ} {A : ℝ}
    (d : WeightedSpectrumData k m v A) (u : ℕ→ℕ) (um : StrictMono u) :
    WeightedSpectrumData (k ∘ u) (m ∘ u) (fun i=>v (u i)) A :=
  ⟨fun i=>d.positive (u i),fun i=>d.ordered (u i),fun i=>d.normalized (u i),
    d.count.comp um.tendsto_atTop,um.tendsto_atTop.eventually d.budget⟩

theorem weighted_bounds {k m : ℕ→ℕ} {v : ∀ i,Fin (k i+m i)→ℝ} {A : ℝ}
    (d : WeightedSpectrumData k m v A) (Ap : 0<A) :
    (∀ᶠ i in atTop,0≤scaledTailRatio v i) ∧
    IsBoundedUnder (·≤·) atTop (scaledTailRatio v) ∧
    (∀ᶠ i in atTop,2≤physicalAspect k m i) := by
  have g := d.count.eventually_gt_atTop 0
  have lo : ∀ᶠ i in atTop,0≤scaledTailRatio v i := g.mono (fun i hi=>by
    have ht : 0<m i := by omega
    have pos : 0≤rho (v i) (k i) := div_nonneg
      (universal_x_nonnegative (by omega) (v i) (d.positive i))
      (universal_y_positive (by omega) (v i) (d.positive i)).le
    exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) pos) (sum_nonneg (fun j _=>(d.positive i _).le)))
  refine ⟨lo,⟨A,eventually_map.mpr ?_⟩,?_⟩
  · filter_upwards [g,d.budget] with i hi hb
    have hk : 0<k i := by omega
    have hm : 0<m i := by omega
    have mass := (normalized_mass_bounds hk hm (v i) (d.positive i) (d.normalized i)).1
    exact (div_le_iff₀ (zero_lt_one.trans_le mass)).mpr
      (hb.trans (le_mul_of_one_le_right Ap.le mass))
  · filter_upwards [g] with i hi
    have p : 0<((min (k i) (m i):ℕ):ℝ) := Nat.cast_pos.mpr hi
    apply (le_div_iff₀ p).mpr
    have L : ((min (k i) (m i):ℕ):ℝ)≤k i := Nat.cast_le.mpr (min_le_left _ _)
    have R : ((min (k i) (m i):ℕ):ℝ)≤m i := Nat.cast_le.mpr (min_le_right _ _)
    push_cast
    simp only [Nat.cast_min] at L R
    linarith only [L,R]

/-- Bounds proved with all indices on one side of balance imply the
global bound. This accounts for arbitrary oscillation of the counts
and all finite and infinite accumulation aspects. -/
theorem weighted_clauses_of_stable_sides
    (finite : ∀ (k m : ℕ→ℕ) (v : ∀ i,Fin (k i+m i)→ℝ) {A X : ℝ},
      0<A → 2≤X → WeightedSpectrumData k m v A →
      ((∀i,k i≤m i) ∨ (∀i,m i≤k i)) →
      Tendsto (physicalAspect k m) atTop (𝓝 X) →
      finiteAspectCoefficient X≤liminf (scaledTailRatio v) atTop)
    (infinite : ∀ (k m : ℕ→ℕ) (v : ∀ i,Fin (k i+m i)→ℝ) {A : ℝ},
      0<A → WeightedSpectrumData k m v A →
      ((∀i,k i≤m i) ∨ (∀i,m i≤k i)) →
      Tendsto (physicalAspect k m) atTop atTop →
      universalCoefficient≤liminf (scaledTailRatio v) atTop) :
    WeightedLower universalCoefficient ∧
    ∀ (k m : ℕ→ℕ) (v : ∀ i,Fin (k i+m i)→ℝ) {A X : ℝ},0<A →
      WeightedSpectrumData k m v A → Tendsto (physicalAspect k m) atTop (𝓝 X) →
      2≤X ∧ finiteAspectCoefficient X≤liminf (scaledTailRatio v) atTop := by
  constructor
  · intro A Ap k m v vp ord norm grow bounded
    let data : WeightedSpectrumData k m v A :=
      ⟨vp,ord,norm,grow,Eventually.of_forall bounded⟩
    obtain ⟨lo,up,asp⟩ := weighted_bounds data Ap
    refine liminf_aspect_assembly (scaledTailRatio v) (physicalAspect k m) (fun i => k i≤m i)
      lo up asp ?_ ?_
    · intro u hu side X X2 hX
      exact (finite_aspect_coefficient_improvement X2).le.trans
        (finite _ _ _ Ap X2 (data.subseq u hu)
          (side.imp id (fun h i=>le_of_not_ge (h i))) hX)
    · intro u hu side hX
      exact infinite _ _ _ Ap (data.subseq u hu)
        (side.imp id (fun h i=>le_of_not_ge (h i))) hX
  · intro k m v A X Ap data hX
    obtain ⟨lo,up,asp⟩ := weighted_bounds data Ap
    have X2 := ge_of_tendsto hX asp
    refine ⟨X2,liminf_aspect_assembly (scaledTailRatio v) (physicalAspect k m) (fun i=>k i≤m i)
      lo up asp ?_ ?_⟩
    · intro u hu side a a2 t
      exact finite _ _ _ Ap X2 (data.subseq u hu)
        (side.imp id (fun h i=>le_of_not_ge (h i))) (hX.comp hu.tendsto_atTop)
    · intro u hu side t
      exfalso
      have L := (hX.comp hu.tendsto_atTop).eventually
        (eventually_lt_nhds (show X<X+1 by linarith))
      have U := t.eventually_ge_atTop (X+1)
      obtain ⟨i,l,u'⟩ := (L.and U).exists
      exact (not_lt_of_ge u') l

#print axioms weighted_clauses_of_stable_sides
end
end VolumePaper.MultiEnd
