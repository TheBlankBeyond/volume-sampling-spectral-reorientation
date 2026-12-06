import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Nat.Find

namespace VolumePaper.MultiEnd
open Module Metric Finset MeasureTheory Set
open scoped BigOperators ENNReal Function

/-- Volumetric packing for the whitening net. The disjoint-ball proof uses
the Haar scaling argument of Mathlib's Besicovitch.card_le_of_separated,
with the radii needed for the Gaussian matrix test. -/
private theorem sphere_packing (t : ℕ) (S : Finset (EuclideanSpace ℝ (Fin t)))
    (unit : ∀x∈S,‖x‖=1)
    (apart : ∀x∈S,∀y∈S,x≠y → (1:ℝ)/64≤dist x y) : S.card≤129^t := by
  let E := EuclideanSpace ℝ (Fin t)
  borelize E
  let μ : Measure E := Measure.addHaar
  let δ : ℝ := 1/128
  let ρ : ℝ := 129/128
  have dp : 0<δ := by norm_num [δ]
  have rp : 0<ρ := by norm_num [ρ]
  let A := ⋃x∈S,ball x δ
  have D : Set.Pairwise (S:Set E) (Disjoint on fun x => ball x δ) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    rw [show δ+δ=1/64 by norm_num [δ]]
    exact apart x hx y hy hxy
  have sub : A⊆ball (0:E) ρ := by
    apply iUnion₂_subset
    intro x hx
    apply ball_subset_ball'
    rw [dist_zero_right,unit x hx]
    norm_num [δ,ρ]
  have I : (S.card:ℝ≥0∞)*ENNReal.ofReal (δ^t)*μ (ball 0 1)≤ENNReal.ofReal (ρ^t)*μ (ball 0 1) := by
    calc
      _ = μ A := by
        change _=μ (⋃x∈S,ball x δ)
        rw [measure_biUnion_finset D (fun _ _ => measurableSet_ball)]
        simp only [μ.addHaar_ball_of_pos _ dp,show finrank ℝ E=t by simp [E],
          sum_const,nsmul_eq_mul,mul_assoc]
      _ ≤ μ (ball (0:E) ρ) := measure_mono sub
      _ = _ := by simp only [μ.addHaar_ball_of_pos _ rp,show finrank ℝ E=t by simp [E]]
  have J := (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne).mp I
  have bound := ENNReal.toReal_le_of_le_ofReal (pow_nonneg rp.le _) J
  have b : (S.card:ℝ)≤(129:ℝ)^t := by simpa [ρ,δ,div_eq_mul_inv,mul_pow] using bound
  exact_mod_cast b

/-- A sphere net of radius 1/64 in euclidean dimension t with at most
129^t points. Every center lies on the unit sphere. -/
theorem gaussian_whitening_sphere_net (t : ℕ) :
    ∃S : Finset (EuclideanSpace ℝ (Fin t)), S.card≤129^t ∧ (∀x∈S,‖x‖=1) ∧
      ∀x : EuclideanSpace ℝ (Fin t),‖x‖=1 → ∃y∈S,dist x y≤1/64 := by
  classical
  let E := EuclideanSpace ℝ (Fin t)
  let P (n : ℕ) := ∃S : Finset E,S.card=n ∧ (∀x∈S,‖x‖=1) ∧
    ∀x∈S,∀y∈S,x≠y → (1:ℝ)/64≤dist x y
  have empty : P 0 := ⟨∅,by simp⟩
  let n := Nat.findGreatest P (129^t)
  obtain ⟨S,card,unit,apart⟩ := Nat.findGreatest_spec (Nat.zero_le (129^t)) empty
  refine ⟨S,sphere_packing t S unit apart,unit,?_⟩
  intro x hx
  by_contra! far
  have fresh : x∉S := by intro xm; have h := far x xm; simp at h; linarith
  have units (y) (hy : y∈insert x S) : ‖y‖=1 := (mem_insert.mp hy).elim (fun e => e ▸ hx) (unit y)
  have sep : ∀u∈insert x S,∀v∈insert x S,u≠v → (1:ℝ)/64≤dist u v := by
    intro u hu v hv ne
    by_cases ueq : u=x
    · subst u
      exact (far v ((mem_insert.mp hv).resolve_left ne.symm)).le
    · have us := (mem_insert.mp hu).resolve_left ueq
      by_cases veq : v=x
      · subst v
        rw [dist_comm]; exact (far u us).le
      · exact apart _ us _ ((mem_insert.mp hv).resolve_left veq) ne
  have upper := Nat.le_findGreatest (P:=P) (sphere_packing t _ units sep) ⟨insert x S,rfl,units,sep⟩
  rw [card_insert_of_notMem fresh,card] at upper
  omega

#print axioms gaussian_whitening_sphere_net
end VolumePaper.MultiEnd
