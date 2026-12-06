import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace VolumePaper.PairEnd
open Real
open scoped Real
noncomputable section

/-- Three projective axes leave a gap of length at least π/3. In doubled
angle coordinates there is a single direction with all three cosines ≤1/2. -/
theorem three_arc_gap (α : Fin 3 → ℝ) (lo : ∀i,0≤α i) (hi : ∀i,α i≤2*π) :
    ∃θ : ℝ,∀i,Real.cos (θ-α i)≤1/2 := by
  have cs {x : ℝ} (lower : π/3≤x) (upper : x≤5*π/3) : Real.cos x≤1/2 := by
    by_cases sm : x≤π
    · rw [←Real.cos_pi_div_three];apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) sm lower
    · rw [←Real.cos_two_pi_sub x,←Real.cos_pi_div_three]
      apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  let σ := Tuple.sort α
  let p := α (σ 0)
  let q := α (σ 1)
  let r := α (σ 2)
  have pq : p≤q := Tuple.monotone_sort α (by decide : (0 : Fin 3)≤1)
  have qr : q≤r := Tuple.monotone_sort α (by decide : (1 : Fin 3)≤2)
  have p0 : 0≤p := lo _
  have r2 : r≤2*π := hi _
  have triples (z : ℝ) (P : Real.cos (z-p)≤1/2) (Q : Real.cos (z-q)≤1/2) (R : Real.cos (z-r)≤1/2) :
      ∀i,Real.cos (z-α i)≤1/2 := by
    intro i
    obtain ⟨j,rfl⟩ := σ.surjective i
    fin_cases j <;> first | exact P | exact Q | exact R
  have flip (x y : ℝ) : Real.cos (x-y)=Real.cos (y-x) := by rw [←Real.cos_neg,neg_sub]
  by_cases big : 2*π/3≤q-p
  · let z := (p+q)/2
    refine ⟨z,triples z (cs (by dsimp [z];linarith) (by dsimp [z];linarith [Real.pi_pos])) ?_ ?_⟩
    · rw [flip];apply cs <;> dsimp [z] <;> linarith [Real.pi_pos]
    · rw [flip];apply cs <;> dsimp [z] <;> linarith [Real.pi_pos]
  by_cases big' : 2*π/3≤r-q
  · let z := (q+r)/2
    refine ⟨z,triples z ?_ ?_ ?_⟩
    · apply cs <;> dsimp [z] <;> linarith [Real.pi_pos]
    · apply cs <;> dsimp [z] <;> linarith [Real.pi_pos]
    · rw [flip];apply cs <;> dsimp [z] <;> linarith [Real.pi_pos]
  let z := (r+p+2*π)/2
  exact ⟨z,triples z (cs (by dsimp [z];linarith [Real.pi_pos]) (by dsimp [z];linarith))
    (cs (by dsimp [z];linarith) (by dsimp [z];linarith)) (cs (by dsimp [z];linarith) (by dsimp [z];linarith [Real.pi_pos]))⟩

/-- Parametrize any normalized real two-vector in the closed angle interval
of the preceding gap lemma. -/
theorem full_circle_phase (x y : ℝ) (norm : x^2+y^2=1) :
    ∃θ : ℝ,0≤θ ∧ θ≤2*π ∧ Real.cos θ=x ∧ Real.sin θ=y := by
  have one : -1≤x ∧ x≤1 := abs_le.mp (by rw [←Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_one.mpr; nlinarith only [norm,sq_nonneg y])
  let p := Real.arccos x
  have co : Real.cos p=x := Real.cos_arccos one.1 one.2
  have si : (Real.sin p)^2=y^2 := by nlinarith only [Real.sin_sq_add_cos_sq p,norm,co,congrArg (fun z => z^2) co]
  have s0 : 0≤Real.sin p := Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp si with eq|eq
  · exact ⟨p,Real.arccos_nonneg _,by linarith [Real.arccos_le_pi x,Real.pi_pos],co,eq⟩
  · exact ⟨2*π-p,by linarith [Real.arccos_le_pi x,Real.pi_pos],by linarith [Real.arccos_nonneg x],by simpa using co,
      by rw [Real.sin_two_pi_sub,eq,neg_neg]⟩

end
end VolumePaper.PairEnd

