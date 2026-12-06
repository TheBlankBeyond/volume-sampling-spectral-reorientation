import VolumePaper.FixedEndChartScore
import VolumePaper.FixedEndChartPenalty

namespace VolumePaper.FixedEnd
open Matrix Finset Filter Set VolumePaper.Model
open scoped Topology
noncomputable section

def chartRowError {n k : ℕ} (O : Square n) (I : Fin k↪Fin n) (D : RMat k n) (i : Fin n) : ℝ :=
  ∑ j,(chartError O I D i j)^2

def chartHardError {n k : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ) (O : Square n)
    (I : Fin k↪Fin n) (D : RMat k n) : ℝ :=
  ∑ i∈chartHard H w,chartRowError O I D i

theorem chart_row_error_nonneg {n k : ℕ} (O : Square n) (I : Fin k↪Fin n) (D : RMat k n) (i : Fin n) :
    0≤chartRowError O I D i := sum_nonneg (fun _ _ => sq_nonneg _)

/-- The chart payoff exceeds a finite threshold exactly when some finite
hard-row penalty already forces every physical selection above that
threshold, up to arbitrary strict weakening of the threshold. -/
theorem chart_score_finite_penalty {n k : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ)
    (O : Square n) (wp : ∀ i,0≤w i) (L : ℝ) (gap : L<chartFixedScore (k:=k) H w O) :
    ∃ T : ℕ,∀ (I : Fin k↪Fin n) (D : RMat k n),
      L<((T:ℝ)+1)*chartHardError H w O I D+chartLoss H w O I D := by
  classical
  let G := chartHard H w
  let P := univ.filter (fun i => 0<chartSpectrum H w i)
  let eG : Fin G.card ≃ G := (Fintype.equivFinOfCardEq (Fintype.card_coe G)).symm
  let eP : Fin P.card ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
  let g (i : Fin G.card) := (eG i).val
  let p (i : Fin P.card) := (eP i).val
  let A (I : Fin k↪Fin n) : RMat G.card k := Oᵀ.submatrix g I
  let B (I : Fin k↪Fin n) : RMat P.card k := Oᵀ.submatrix p I
  let U : RMat G.card n := Oᵀ.submatrix g id
  let V : RMat P.card n := Oᵀ.submatrix p id
  let weights (i : Fin P.card) := chartSpectrum H w (p i)
  have pos i : 0<weights i := (mem_filter.mp (eP i).property).2
  have wn i : 0≤chartSpectrum H w i := by
    unfold chartSpectrum
    split <;> first | exact wp i | exact inv_nonneg.mpr (wp i)
  letI : Fintype (Fin k ↪ Fin n) := Fintype.ofFinite _
  have h₁ (I : Fin k↪Fin n) (D : RMat k n) :
      (∑ i, (1 : Fin G.card→ℝ) i * ∑ j,((A I*D) i j-U i j)^2) =
        chartHardError H w O I D := by
    simp only [Pi.one_apply,one_mul]
    have he (i : Fin G.card) (j : Fin n) : ((A I*D) i j-U i j)^2=(chartError O I D (g i) j)^2 := by
      rw [←neg_sq]
      congr 1
      change -((A I*D) i j-U i j)=U i j-(A I*D) i j
      ring
    simp_rw [he]
    unfold chartHardError
    rw [←Finset.sum_coe_sort G (chartRowError O I D)]
    exact eG.sum_comp (fun i => chartRowError O I D i.val)
  have h₂ (I : Fin k↪Fin n) (D : RMat k n) :
      (∑ i,weights i*∑ j,((B I*D) i j-V i j)^2)=chartLoss H w O I D := by
    have he (i : Fin P.card) (j : Fin n) : ((B I*D) i j-V i j)^2=(chartError O I D (p i) j)^2 := by
      rw [←neg_sq]
      congr 1
      change -((B I*D) i j-V i j)=V i j-(B I*D) i j
      ring
    simp_rw [he]
    change (∑ i, weights i*chartRowError O I D (p i))=_
    calc
      _ = ∑ i : P,chartSpectrum H w i.val*chartRowError O I D i.val :=
        eP.sum_comp (fun i => chartSpectrum H w i.val*chartRowError O I D i.val)
      _ = _ := by
        rw [Finset.sum_coe_sort P (fun i => chartSpectrum H w i*chartRowError O I D i)]
        unfold chartLoss
        apply sum_subset (filter_subset _ _)
        intro i _ hi
        have notpos : ¬ 0<chartSpectrum H w i := by simpa [P] using hi
        rw [le_antisymm (le_of_not_gt notpos) (wn i),zero_mul]
  have fits (I : Fin k↪Fin n) (D : RMat k n) (h : A I*D=U) : ∀ i∈G,∀ j,chartError O I D i j=0 := by
    intro i hi j
    obtain ⟨a,ha⟩ := eG.surjective ⟨i,hi⟩
    have eq : g a=i := congrArg Subtype.val ha
    subst i
    change U a j-(A I*D) a j=0
    rw [h,sub_self]
  obtain ⟨T,HT⟩ := chart_common_finite_penalty A B U V weights pos L (fun I D hf => by
    change L<∑ i,weights i*∑ j,((B I*D) i j-V i j)^2
    rw [h₂]
    exact gap.trans_le (csInf_le (chart_costs_bddBelow H w O wp) ⟨I,D,fits I D hf,rfl⟩))
  refine ⟨T,fun I D => ?_⟩
  have c := HT I D
  change L<((T:ℝ)+1)*(∑ i,(1 : Fin G.card→ℝ) i*∑ j,((A I*D) i j-U i j)^2)+
    ∑ i,weights i*∑ j,((B I*D) i j-V i j)^2 at c
  rwa [h₁,h₂] at c

#print axioms chart_score_finite_penalty

end
end VolumePaper.FixedEnd
