import VolumePaper.MultiEndGaussianNestedWitness
import VolumePaper.MultiEndRidgeBudget

namespace VolumePaper.MultiEnd
open Module Matrix Finset MeasureTheory ProbabilityTheory InnerProductSpace Real VolumePaper.Model
open scoped BigOperators RealInnerProductSpace

private abbrev KernelMinor (t : ℕ) := Σp : GaussianNestedPair t,Finset (Fin (t-p.val.1.card))

private theorem kernel_minor_count (t : ℕ) : Fintype.card (KernelMinor t)≤3^(4*(2*t)) := by
  classical
  rw [Fintype.card_sigma]
  have cnt (p : GaussianNestedPair t) : Fintype.card (Finset (Fin (t-p.val.1.card)))≤(3:ℕ)^t := by
    simp only [Fintype.card_finset,Fintype.card_fin]
    exact (Nat.pow_le_pow_left (by omega : 2≤3) _).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
  have all := sum_le_sum (s:=univ) (fun p _ => cnt p)
  simp only [sum_const,card_univ,nsmul_eq_mul] at all
  apply all.trans
  apply (Nat.mul_le_mul_right _ (gaussian_nested_pair_count t)).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- In a single sampled physical frame, every coordinate principal minor
of every nested projected Gram obeys its actual inverse-trace lower bound.
The square-root deletion window absorbs the extra choice of minor. -/
theorem gaussian_nested_minor_witness {t h : ℕ} (ht : 4≤t) (hp : 0<h)
    (size : 3*sqrt (2*t:ℕ)≤h) :
    ∃ x : Fin (4*t) → GaussianSpace t,
      (rawColumns x*(rawColumns x)ᵀ-((t:ℝ)/64) • (1 : Square t)).PosSemidef ∧
      ∀p : GaussianNestedPair t,
        let E := p.val.1
        let D := p.val.2
        let v := t-E.card
        ∃g : Fin v → GaussianSpace t,Orthonormal ℝ g ∧ LinearIndependent ℝ (fun j : E => x j) ∧
          (∀i : Fin v,∀j∈E,inner ℝ (g i) (x j)=0) ∧
          let M : RMat D.card v := fun i j => inner ℝ (g j) (x (D.equivFin.symm i))
          ∀J : Finset (Fin v),(principal (Mᵀ*M) J).PosDef ∧
            (J.card-h:ℕ)/((7/2:ℝ)*(D.card-J.card+h:ℕ))≤(principal (Mᵀ*M) J)⁻¹.trace := by
  classical
  let μ := Measure.pi (fun _ : Fin (4*t+t) => stdGaussian (GaussianSpace t))
  let ν := Measure.pi (fun _ : Fin (4*t) => stdGaussian (GaussianSpace t))
  let d (i : KernelMinor t) := i.1.val.2.card-i.2.card+h
  let r (i : KernelMinor t) := i.2.card
  let v (p : GaussianNestedPair t) := t-p.val.1.card
  let lab (i : KernelMinor t) : Fin i.2.card ↪ Fin t := i.2.equivFin.symm.toEmbedding.trans
    ((Function.Embedding.subtype _).trans (kernelSuffix i.1))
  have dims (i : KernelMinor t) : i.2.card≤v i.1 := i.2.card_le_univ.trans_eq (Fintype.card_fin _)
  have test (i : KernelMinor t) := gaussian_near_square_labeled (gaussianNestedLabels i.1) (lab i)
    ((dims i).trans (by dsimp [v]; have := i.1.property.2.2; omega)) hp
  choose F meas cost protect using test
  have count0 := gaussian_grouped_tests μ (2*t) h d r (fun i => by dsimp [d]; omega)
    (fun i => (dims i).trans (by dsimp [v]; omega)) size (kernel_minor_count t) F cost
  have count : μ.real (⋃p,F p)≤exp (-(t:ℝ)/2) := count0.trans (exp_le_exp.mpr (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) t]))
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
  have good : y∉H ∧ ∀p,y∉F p := by simpa only [Set.mem_union,Set.mem_iUnion,not_or,not_exists] using hy
  refine ⟨part y,safe _ (fun z => good.1 (subset_toMeasurable ν W z)),?_⟩
  intro p
  let a (j : Fin t) := y (gaussianNestedLabels p (.inl j))
  let g (i : Fin (v p)) := gramSchmidtNormed ℝ a (kernelSuffix p i)
  have spec (J : Finset (Fin (v p))) := protect ⟨p,J⟩ y (good.2 ⟨p,J⟩)
  have li : LinearIndependent ℝ a := (spec ∅).1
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
  · dsimp only
    intro J
    let M : RMat p.val.2.card (v p) := fun i j => inner ℝ (g j) (part y (p.val.2.equivFin.symm i))
    let P := principal (Mᵀ*M) J
    let e := J.equivFin.symm
    have one := (spec J).2
    change (P.submatrix e e).PosDef ∧ (J.card-h:ℕ)/((7/2:ℝ)*(p.val.2.card-J.card+h:ℕ))≤(P.submatrix e e)⁻¹.trace at one
    rw [inv_submatrix_equiv] at one
    have pos := one.1.submatrix (e:=e.symm) e.symm.injective
    have same : (P.submatrix e e).submatrix e.symm e.symm=P := by ext; simp
    rw [same] at pos
    exact ⟨pos,one.2.trans_eq (e.sum_comp (fun j => P⁻¹ j j))⟩

#print axioms gaussian_nested_minor_witness
end VolumePaper.MultiEnd
