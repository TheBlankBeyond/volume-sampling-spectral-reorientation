import VolumePaper.FixedEndChartFit
import VolumePaper.FixedEndChartFeasible

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model
open scoped Topology
noncomputable section

def chartHard {n : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ) : Finset (Fin n) :=
  H.filter (fun j => w j=0)

def chartError {n k : ℕ} (O : Square n) (I : Fin k↪Fin n) (D : RMat k n) :
    Square n := Oᵀ - (Oᵀ.submatrix id I)*D

def chartLoss {n k : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ) (O : Square n)
    (I : Fin k↪Fin n) (D : RMat k n) : ℝ :=
  ∑ i,chartSpectrum H w i*(∑ j,(chartError O I D i j)^2)

/-- A fixed feasible physical selection admits nearby exact hard-row
fits whose finite cost tends to that of its limiting fit. This is the
joint upper comparison at all mixed zero/infinite spectral faces. -/
theorem chart_strict_fit_near {n k : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ)
    (O : Square n) (hO : Orthogonal O) (I : Fin k↪Fin n) (D : RMat k n)
    (fit : ∀ i∈chartHard H w,∀ j,chartError O I D i j=0)
    (b : ℝ) (below : chartLoss H w O I D<b) :
    ∀ᶠ z : (Fin n→ℝ)×Square n in 𝓝 (w,O),
      ∃ E : RMat k n,(∀ i∈chartHard H z.1,∀ j,chartError z.2 I E i j=0) ∧
        chartLoss H z.1 z.2 I E<b := by
  let G := chartHard H w
  let eG : Fin G.card≃G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  let g (i : Fin G.card) := (eG i).val
  let X (Q : Square n) : RMat G.card k := Qᵀ.submatrix g I
  let Y (Q : Square n) : RMat G.card n := Qᵀ.submatrix g id
  have gh : ∀ i,g i∈G := fun i => (eG i).property
  have AB : X O*D=Y O := by
    ext i j
    have h := fit (g i) (gh i) j
    change (Y O) i j-(X O*D) i j=0 at h
    symm
    exact sub_eq_zero.mp h
  have orth : Y O*(Y O)ᵀ=1 := by
    ext i j
    have eq := congrArg (fun A : Square n => A (g i) (g j)) (show Oᵀ*O=1 from hO)
    have gi : Function.Injective g := Subtype.val_injective.comp eG.injective
    simpa [Y,Matrix.mul_apply,Matrix.one_apply,gi.eq_iff] using eq
  have gram := chart_exact_fit_full_row_rank (X O) (Y O) D AB orth
  obtain ⟨C,hC,value,good⟩ := chart_hard_fit_perturb (X O) (Y O) D AB gram
  have Xc : Continuous X :=
    continuous_matrix (fun i j => continuous_apply_apply (I j) (g i))
  have Yc : Continuous Y :=
    continuous_matrix (fun i j => continuous_apply_apply j (g i))
  let E (Q : Square n) := C (X Q,Y Q)
  have Ec : ContinuousAt E O := by
    change ContinuousAt (C ∘ fun Q => (X Q,Y Q)) O
    exact ContinuousAt.comp hC (Xc.prodMk Yc).continuousAt
  have E0 : E O=D := value
  have near : ∀ᶠ Q : Square n in 𝓝 O, X Q*E Q=Y Q := (Xc.prodMk Yc).continuousAt.eventually good
  have all : ∀ᶠ z : (Fin n→ℝ)×Square n in 𝓝 (w,O),
      ∀ i∈G,∀ j,chartError z.2 I (E z.2) i j=0 := by
    filter_upwards [continuous_snd.continuousAt.eventually near] with z hz i hi j
    obtain ⟨a,eq⟩ := eG.surjective ⟨i,hi⟩
    have gi : g a=i := congrArg Subtype.val eq
    subst i
    change (Y z.2) a j-(X z.2*E z.2) a j=0
    rw [hz,sub_self]
  have wnear : ∀ᶠ z : (Fin n→ℝ)×Square n in 𝓝 (w,O),chartHard H z.1⊆G := by
    have nh (i : Fin n) : ∀ᶠ z : (Fin n→ℝ)×Square n in 𝓝 (w,O), i∈chartHard H z.1 → i∈G := by
      by_cases hi : i∈H
      · by_cases z : w i=0
        · exact Eventually.of_forall (fun _ _ => mem_filter.mpr ⟨hi,z⟩)
        · have c : Continuous (fun z : (Fin n→ℝ)×Square n => z.1 i) :=
            (continuous_apply i).comp continuous_fst
          filter_upwards [c.continuousAt.eventually_ne z] with t ht inear
          exact False.elim (ht (mem_filter.mp inear).2)
      · exact Eventually.of_forall (fun _ p => False.elim (hi (mem_filter.mp p).1))
    apply Filter.eventually_all.mpr nh |>.mono
    intro _
    exact fun h i hi => h i hi
  let loss (z : (Fin n→ℝ)×Square n) :=
    ∑ i∈Gᶜ,chartSpectrum H z.1 i*(∑ j,(chartError z.2 I (E z.2) i j)^2)
  have lc : ContinuousAt loss (w,O) := by
    unfold loss
    apply tendsto_finsetSum
    intro i hi
    apply ContinuousAt.mul
    · have c : Continuous (fun z : (Fin n→ℝ)×Square n => z.1 i) :=
        (continuous_apply i).comp continuous_fst
      by_cases m : i∈H
      · have nw : w i≠0 := fun z => (mem_compl.mp hi) (mem_filter.mpr ⟨m,z⟩)
        simpa only [chartSpectrum,if_pos m] using c.continuousAt.inv₀ nw
      · simpa only [chartSpectrum,if_neg m] using c.continuousAt
    · apply tendsto_finsetSum
      intro j _
      have ec : ContinuousAt (fun z : (Fin n→ℝ)×Square n => E z.2) (w,O) :=
        ContinuousAt.comp (f:=Prod.snd) (g:=E) Ec continuous_snd.continuousAt
      have xc : Continuous (fun z : (Fin n→ℝ)×Square n => z.2ᵀ.submatrix id I) :=
        continuous_matrix (fun i j => (continuous_apply_apply (I j) i).comp continuous_snd)
      have yc : Continuous (fun z : (Fin n→ℝ)×Square n => z.2ᵀ) :=
        continuous_snd.matrix_transpose
      have mp : Continuous (fun p : RMat n k × RMat k n => p.1*p.2) :=
        continuous_fst.matrix_mul continuous_snd
      have mc : ContinuousAt (fun z : (Fin n→ℝ)×Square n => (z.2ᵀ.submatrix id I)*E z.2) (w,O) :=
        ContinuousAt.comp mp.continuousAt (xc.continuousAt.prodMk ec)
      have cc := yc.continuousAt.sub mc
      exact ((continuous_apply_apply i j).continuousAt.comp cc).pow 2
  have old : loss (w,O)=chartLoss H w O I D := by
    unfold loss chartLoss
    rw [E0,←sum_add_sum_compl G (fun i => chartSpectrum H w i*∑ j,(chartError O I D i j)^2)]
    have ez : (∑ i∈G,chartSpectrum H w i*∑ j,(chartError O I D i j)^2)=0 := by
      exact sum_eq_zero (fun i hi => by simp [fit i hi])
    rw [ez,zero_add]
  have eventual : ∀ᶠ z in 𝓝 (w,O),loss z<b := lc.tendsto.eventually_lt_const (old.symm ▸ below)
  filter_upwards [all,wnear,eventual] with z hz hsub hlt
  refine ⟨E z.2,fun i hi j => hz i (hsub hi) j,?_⟩
  apply lt_of_eq_of_lt _ hlt
  unfold chartLoss loss
  rw [←sum_add_sum_compl G (fun i => chartSpectrum H z.1 i*∑ j,(chartError z.2 I (E z.2) i j)^2)]
  have ez : (∑ i∈G,chartSpectrum H z.1 i*∑ j,(chartError z.2 I (E z.2) i j)^2)=0 := by
    exact sum_eq_zero (fun i hi => by simp [hz i hi])
  rw [ez,zero_add]

#print axioms chart_strict_fit_near
end
end VolumePaper.FixedEnd
