import VolumePaper.DesignBarrierStep
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Support

namespace VolumePaper.FixedEnd
open Finset Set Matrix MeasureTheory VolumePaper.Model VolumePaper.Design
open scoped BigOperators
noncomputable section

/-- In finite dimension a compact moment set has compact convex hull.
Carathéodory gives a finite union of continuous images of simplices times
finite powers of the original compact set. -/
private theorem compact_moment_hull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  let atoms (m : ℕ) : Set (Fin m → E) := {z | ∀ i, z i ∈ s}
  let D (m : ℕ) := (stdSimplex ℝ (Fin m)) ×ˢ (atoms m)
  let f (m : ℕ) := fun z : (Fin m → ℝ) × (Fin m → E) => ∑ i, z.1 i • z.2 i
  let J := Finset.range (Module.finrank ℝ E + 2)
  have im : convexHull ℝ s = ⋃ m ∈ J, f m '' D m := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι,inst,z,w,hz,hind,hw,hm,he⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      have hc : Fintype.card ι ≤ Module.finrank ℝ E+1 := hind.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      apply Set.mem_iUnion₂.mpr
      refine ⟨Fintype.card ι,Finset.mem_range.mpr (by omega),⟨(w ∘ e,z ∘ e),?_,?_⟩⟩
      · exact ⟨⟨fun i => (hw _).le,(e.sum_comp w).trans hm⟩,
          fun i => hz ⟨e i,rfl⟩⟩
      · exact (e.sum_comp (fun a => w a • z a)).trans he
    · intro hx
      obtain ⟨m,_,⟨w,z⟩,hz,rfl⟩ := Set.mem_iUnion₂.mp hx
      exact mem_convexHull_of_exists_fintype w z hz.1.1 hz.1.2 hz.2 rfl
  rw [im]
  apply J.isCompact_biUnion
  intro m _
  have ha : IsCompact (atoms m) := isCompact_pi_infinite (fun _ => hs)
  exact ((isCompact_stdSimplex ℝ (Fin m)).prod ha).image (by unfold f; fun_prop)

/-- Every compactly supported isotropic probability measure admits an
ordinary finite isotropic sublaw whose atoms all lie in its support.
Consequently any minimizing word of this finite law consists of genuine
support points, including for a singular prior. -/
theorem compact_observable_sublaw {r : ℕ} {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (K : Set Ω) (hc : IsCompact K)
    (hK : ∀ᵐ x ∂μ, x∈K) (V : Ω → Fin r → ℝ) (hV : Continuous V)
    (q : Ω → (Fin r × Fin r → ℝ)) (hq : ∀ x j, q x j = V x j.1*V x j.2)
    (hi : Integrable q μ) (hm : ∫ x, q x ∂μ = fun j => if j.1=j.2 then 1 else 0) :
    ∃ m : ℕ, ∃ (p : Fin m → ℝ) (a : Fin m → Ω), Isotropic p (V ∘ a) ∧ ∀ i, a i ∈ K := by
  classical
  have hf : Continuous q := by
    apply continuous_pi
    intro j
    simp_rw [hq]
    fun_prop
  let S := q '' K
  have hs : IsCompact S := hc.image hf
  have hmem : ∫ x, q x ∂μ ∈ convexHull ℝ S :=
    (convex_convexHull ℝ S).integral_mem (compact_moment_hull hs).isClosed
      (hK.mono (fun x hx => subset_convexHull ℝ S ⟨_,hx,rfl⟩)) hi
  obtain ⟨ι,inst,z,w,hz,_,hw,hsum,hav⟩ := eq_pos_convex_span_of_mem_convexHull hmem
  have hz' (i) : ∃ x ∈ K, q x=z i := hz ⟨i,rfl⟩
  choose v hv hqv using hz'
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι,w ∘ e,v ∘ e,⟨fun i => hw _,(e.sum_comp w).trans hsum,?_⟩,fun i => hv _⟩
  ext a b
  have h := congrFun (hav.trans hm) (a,b)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
  simp only [Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul,Function.comp_apply,
    Matrix.one_apply]
  calc
    _ = ∑ i, w i * (V (v i) a*V (v i) b) := e.sum_comp (fun i => w i * (V (v i) a*V (v i) b))
    _ = _ := by simpa only [← hqv,hq] using h

end
end VolumePaper.FixedEnd
