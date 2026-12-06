import VolumePaper.MultiEndGaussianNestedLabels
import VolumePaper.MultiEndGaussianNestedIndex
import VolumePaper.MultiEndGaussianGrouped
import VolumePaper.MultiEndGaussianWhitening

namespace VolumePaper.MultiEnd
open Module Matrix Finset MeasureTheory ProbabilityTheory InnerProductSpace Real VolumePaper.Model
open scoped BigOperators RealInnerProductSpace

/-- The full second rough Gaussian lemma. Every disjoint physical pair
E,D with |E|≤t≤|E|+|D| is available on the same sample. The number
of orthonormal test vectors is exactly the kernel dimension. -/
theorem gaussian_nested_raw_witness {t h : ℕ} (ht : 4≤t) (hp : 0<h) (size : 3*sqrt t≤h) :
    ∃ x : Fin (4*t) → GaussianSpace t,
      (rawColumns x*(rawColumns x)ᵀ-((t:ℝ)/64) • (1 : Square t)).PosSemidef ∧
      ∀p : GaussianNestedPair t,
        let E := p.val.1
        let D := p.val.2
        let v := t-E.card
        ∃g : Fin v → GaussianSpace t,Orthonormal ℝ g ∧ LinearIndependent ℝ (fun j : E => x j) ∧
          (∀i : Fin v,∀j∈E,⟪g i,x j⟫_ℝ=0) ∧
          let M : RMat D.card v := fun i j => ⟪g j,x (D.equivFin.symm i)⟫_ℝ
          (Mᵀ*M).PosDef ∧ (v-h:ℕ)/((7/2:ℝ)*(D.card-v+h:ℕ))≤(Mᵀ*M)⁻¹.trace := by
  classical
  let μ := Measure.pi (fun _ : Fin (4*t+t) => stdGaussian (GaussianSpace t))
  let ν := Measure.pi (fun _ : Fin (4*t) => stdGaussian (GaussianSpace t))
  let d (p : GaussianNestedPair t) := p.val.2.card-(t-p.val.1.card)+h
  let v (p : GaussianNestedPair t) := t-p.val.1.card
  have test (p : GaussianNestedPair t) := gaussian_near_square_labeled (gaussianNestedLabels p)
    (kernelSuffix p) (by have := p.property.2.2; omega) hp
  choose F meas cost protect using test
  have count : μ.real (⋃p,F p)≤exp (-(t:ℝ)/2) := gaussian_grouped_tests μ t h d v
    (fun _ => by dsimp [d]; omega) (fun _ => Nat.sub_le _ _) size
    (gaussian_nested_pair_count t) F cost
  obtain ⟨W,mass,safe⟩ := gaussian_whitening_exception t
  let part (y : Fin (4*t+t) → GaussianSpace t) (i : Fin (4*t)) := y (i.castAdd t)
  have law : MeasurePreserving part μ ν := iid_restrict_labels (stdGaussian (GaussianSpace t))
    (Fin.castAddEmb (n:=4*t) t)
  let H := part ⁻¹' toMeasurable ν W
  have lift : μ.real H≤2*exp (-(t:ℝ)) := by
    rw [show μ.real H=ν.real W by
      unfold H
      rw [←map_measureReal_apply_of_aemeasurable law.aemeasurable (measurableSet_toMeasurable ν W),
        law.map_eq,measureReal_def,measure_toMeasurable]
      rfl]
    exact mass
  have budget : μ.real (H ∪ ⋃p,F p)<1 := by
    have joint := measureReal_union_le (μ:=μ) H (⋃p,F p)
    have tp : (4:ℝ)≤t := by exact_mod_cast ht
    have inv (z a : ℝ) (za : a≤z) (ap : 0≤a) : exp (-z)≤1/(1+a) := by
      rw [Real.exp_neg,←one_div]
      apply one_div_le_one_div_of_le (by linarith)
      linarith only [Real.add_one_le_exp z,za]
    have e1 := inv t 4 tp (by norm_num)
    have e2 := inv ((t:ℝ)/2) 2 (by linarith) (by norm_num)
    rw [←neg_div] at e2
    linarith
  obtain ⟨y,hy⟩ : ∃y,y∉H ∪ ⋃p,F p := by
    by_contra! all
    rw [Set.eq_univ_of_forall all,measureReal_univ_eq_one] at budget
    exact (lt_irrefl _ budget)
  have good : y∉H ∧ ∀p,y∉F p := by simpa using hy
  refine ⟨part y,safe _ (fun z => good.1 (subset_toMeasurable ν W z)),?_⟩
  intro p
  let a (j : Fin t) := y (gaussianNestedLabels p (.inl j))
  let g (i : Fin (v p)) := gramSchmidtNormed ℝ a (kernelSuffix p i)
  have spec := protect p y (good.2 p)
  have li : LinearIndependent ℝ a := spec.1
  refine ⟨g,(gramSchmidtNormed_orthonormal li).comp _ (kernelSuffix p).injective,?_,?_,?_⟩
  · let emb (j : p.val.1) : Fin t :=
      ⟨(p.val.1.equivFin j).val,lt_of_lt_of_le (p.val.1.equivFin j).isLt p.property.2.1⟩
    have inj : Function.Injective emb := fun _ _ eq => p.val.1.equivFin.injective (Fin.ext (congrArg (fun i : Fin t => i.val) eq))
    convert li.comp emb inj using 1
    funext j
    change part y j.val=a (emb j)
    rw [show a (emb j)=_ from congrArg y (gaussianNestedLabels_first p (p.val.1.equivFin j))]
    simp [part]
  · intro i j hj
    let k := p.val.1.equivFin ⟨j,hj⟩
    let s : Fin t := ⟨k.val,lt_of_lt_of_le k.isLt p.property.2.1⟩
    have sj : a s=part y j := by
      change y (gaussianNestedLabels p (.inl s))=_
      rw [gaussianNestedLabels_first p k]
      simp [k,part]
    have small : s<kernelSuffix p i := by
      change k.val<p.val.1.card+i.val
      have := k.isLt
      omega
    change ⟪gramSchmidtNormed ℝ a (kernelSuffix p i),part y j⟫_ℝ=0
    rw [←sj]
    simp [gramSchmidtNormed,inner_smul_left,gramSchmidt_inv_triangular ℝ a small]
  · change _ ∧ _
    convert spec.2 using 2 <;>
      simp only [rawColumns,testedKernelColumns,gaussianNestedLabels_more,part,g,a,WithLp.ofLp_toLp]

#print axioms gaussian_nested_raw_witness
end VolumePaper.MultiEnd
