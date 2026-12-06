import VolumePaper.MultiEndGaussianKernelLaw
import VolumePaper.MultiEndGaussianNearSquare

namespace VolumePaper.MultiEnd
open Module Finset Matrix MeasureTheory ProbabilityTheory InnerProductSpace
open scoped BigOperators RealInnerProductSpace

/-- Transferring the completed-frame Fubini law to arbitrary disjoint
labeled rows and combining it with the near-square column estimate. -/
theorem gaussian_near_square_labeled {N t u v h : ℕ}
    (e : Fin t ⊕ Fin u ↪ Fin N) (f : Fin v ↪ Fin t) (fit : v≤u) (hp : 0<h) :
    let E := GaussianSpace t
    let μ := Measure.pi (fun _ : Fin N => stdGaussian E)
    ∃ W : Set (Fin N → E),MeasurableSet W ∧
      μ.real W≤(2:ℝ)^v*Real.exp (-((h:ℝ)*(u-v+h:ℕ)*((7:ℝ)/2-1-Real.log (7/2))/2)) ∧
      ∀x∉W,let a := fun i => x (e (.inl i))
        let b := fun j => x (e (.inr j))
        let M := rawColumns (testedKernelColumns f a b)
        LinearIndependent ℝ a ∧ (Mᵀ*M).PosDef ∧
          (v-h:ℕ)/((7/2:ℝ)*(u-v+h:ℕ))≤(Mᵀ*M)⁻¹.trace := by
  classical
  let E := GaussianSpace t
  let μ := Measure.pi (fun _ : Fin N => stdGaussian E)
  let a (x : Fin N → E) (i : Fin t) := x (e (.inl i))
  let b (x : Fin N → E) (i : Fin u) := x (e (.inr i))
  let F (x : Fin N → E) := testedKernelColumns f (a x) (b x)
  have split : MeasurePreserving (fun x : Fin N → E => (a x,b x)) μ
      ((Measure.pi (fun _ : Fin t => stdGaussian E)).prod (Measure.pi (fun _ : Fin u => stdGaussian E))) :=
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin t ⊕ Fin u => stdGaussian E)).comp
      (iid_restrict_labels _ e)
  have joint := tested_kernel_columns_joint (t:=t) (u:=u) (v:=v) f
  have law0 := joint.comp split
  have law : MeasurePreserving F μ (Measure.pi (fun _ : Fin v => stdGaussian (GaussianSpace u))) := law0
  obtain ⟨W,meas,prob,spec⟩ := gaussian_near_square_columns fit hp
  let G := {x : Fin N → E | LinearIndependent ℝ (a x)}
  have rankms : MeasurableSet {a : Fin t → E | LinearIndependent ℝ a} :=
    isOpen_setOf_linearIndependent.measurableSet
  have alt : MeasurePreserving a μ (Measure.pi (fun _ : Fin t => stdGaussian E)) :=
    iid_restrict_labels _ (Function.Embedding.inl.trans e)
  have mg : MeasurableSet G := alt.measurable rankms
  have gp := gaussian_columns_general_position (E:=E) t (by simp [E])
  rw [←alt.map_eq,ae_map_iff alt.aemeasurable rankms] at gp
  have nul : μ.real Gᶜ=0 := by
    change μ.real {x | ¬LinearIndependent ℝ (a x)}=0
    rw [measureReal_def,ae_iff.mp gp]; rfl
  refine ⟨F ⁻¹' W ∪ Gᶜ,(law.measurable meas).union mg.compl,?_,?_⟩
  · have step := measureReal_union_le (μ:=μ) (F ⁻¹' W) Gᶜ
    rw [nul,add_zero,←map_measureReal_apply_of_aemeasurable law.aemeasurable meas,law.map_eq] at step
    exact step.trans prob
  · intro x hx
    have hx' : F x∉W ∧ LinearIndependent ℝ (a x) := by simpa [not_or,G] using hx
    exact ⟨hx'.2,spec _ hx'.1⟩

#print axioms gaussian_near_square_labeled
end VolumePaper.MultiEnd
