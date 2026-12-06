import PriceOfChoosingTwo.MatrixBridge
import VolumePaper.PairEndConcentrationRigidity
import VolumePaper.FixedEndChartInterior
import VolumePaper.UniversalInfimum

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators
noncomputable section

def originalPairEmbedding (i : Fin 6) : Fin 2↪Fin 4 :=
  ⟨PriceOfChoosingTwo.pairEmbedding i,by decide +revert⟩

def originalPairLabels (i : Fin 6) : Finset (Fin 4) :=
  matchedPositions (originalPairEmbedding i)

theorem original_pair_labels_card (i : Fin 6) : (originalPairLabels i).card=2 := by
  simp [originalPairLabels,matchedPositions]

theorem original_pair_labels_complete (I : Finset (Fin 4)) (h : I.card=2) :
    ∃ i : Fin 6,originalPairLabels i=I := by
  have all : ∀ I : Finset (Fin 4),I.card=2→∃ i : Fin 6,originalPairLabels i=I := by decide
  exact all I h

theorem original_pair_labels_complement (i : Fin 6) :
    (originalPairLabels i)ᶜ=originalPairLabels i.rev := by decide +revert

/-- The published residual is the same physical coordinate residual as in
the present manuscript, with the same set of selected row labels. -/
theorem original_four_residual (K : Square 4) (hK : K.PosDef) (i : Fin 6) :
    residual K (originalPairLabels i)=PriceOfChoosingTwo.residual K i := by
  rw [PriceOfChoosingTwo.residual_inverse_complement K hK i,Model.residual,original_pair_labels_complement]
  let J := originalPairLabels i.rev
  let e : Fin 2≃J := VolumePaper.FixedEnd.chartColumnEquiv (originalPairEmbedding i.rev)
  let B := principal K⁻¹ J
  have emb : B.submatrix e e=K⁻¹.submatrix (PriceOfChoosingTwo.pairEmbedding i.rev)
      (PriceOfChoosingTwo.pairEmbedding i.rev) := rfl
  unfold PriceOfChoosingTwo.inversePairPayoff
  rw [←emb,inv_submatrix_equiv]
  change (B⁻¹).trace=(B⁻¹.submatrix e e).trace
  unfold Matrix.trace
  exact (Equiv.sum_comp e (Matrix.diag B⁻¹)).symm

theorem original_four_best_pair (K : Square 4) (hK : K.PosDef) :
    PriceOfChoosingTwo.bestPair K=sInf {z | ∃ I : Finset (Fin 4),I.card=2 ∧ z=residual K I} := by
  have witness : ∃ z : ℝ, z∈{z | ∃ I : Finset (Fin 4),I.card=2 ∧ z=residual K I} :=
    ⟨_,originalPairLabels 0,original_pair_labels_card 0,rfl⟩
  have bdd : BddBelow {z | ∃ I : Finset (Fin 4),I.card=2 ∧ z=residual K I} := by
    refine ⟨0,?_⟩
    rintro _ ⟨I,_,rfl⟩
    exact ((hK.inv.submatrix (Subtype.val_injective (p:=fun i => i∈Iᶜ))).inv).posSemidef.trace_nonneg
  apply le_antisymm
  · apply le_csInf witness
    rintro _ ⟨I,hi,rfl⟩
    obtain ⟨j,rfl⟩ := original_pair_labels_complete I hi
    rw [original_four_residual K hK j]
    exact inf'_le _ (mem_univ j)
  · unfold PriceOfChoosingTwo.bestPair
    apply (le_inf'_iff _ _).mpr
    intro j _
    rw [←original_four_residual K hK j]
    exact csInf_le bdd ⟨originalPairLabels j,original_pair_labels_card j,rfl⟩

theorem original_four_mean (v : Fin 4→ℝ) : y v 2=PriceOfChoosingTwo.classicalY v := by
  have p2 : (univ : Finset (Fin 4)).powersetCard 2 =
      {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}} := by decide
  have p3 : (univ : Finset (Fin 4)).powersetCard 3 =
      {{0,1,2},{0,1,3},{0,2,3},{1,2,3}} := by decide
  simp only [y,elementary,p2,p3,PriceOfChoosingTwo.classicalY,PriceOfChoosingTwo.spectrumE2,
    PriceOfChoosingTwo.spectrumE3]
  repeat' first | rw [Finset.sum_insert (by decide)] | rw [Finset.prod_insert (by decide)]
  simp only [Finset.sum_singleton,Finset.prod_singleton]
  repeat' rw [Finset.prod_insert (by decide)]
  simp only [Finset.prod_singleton]
  ring

theorem original_four_ratio (v : Fin 4→ℝ) (vp : ∀ i,0<v i) :
    rho v 2=PriceOfChoosingTwo.normalizedWorst v := by
  rw [rho,PriceOfChoosingTwo.normalizedWorst,original_four_mean]
  congr 1
  unfold x PriceOfChoosingTwo.worstOrientationBest
  congr 1
  ext z
  constructor
  · rintro ⟨O,ho,rfl⟩
    have he : PriceOfChoosingTwo.realOrthogonal Oᵀ := by
      change (Oᵀ)ᵀ*Oᵀ=1
      rw [transpose_transpose]
      exact mul_eq_one_comm.mp ho
    refine ⟨Oᵀ,he,?_⟩
    rw [←original_four_best_pair _ (orientation_posDef v vp O ho)]
    simp [orientation,PriceOfChoosingTwo.orbitKernel]
  · rintro ⟨O,ho,rfl⟩
    have he : Orthogonal Oᵀ := by
      change (Oᵀ)ᵀ*Oᵀ=1
      rw [transpose_transpose]
      exact mul_eq_one_comm.mp ho
    refine ⟨Oᵀ,he,?_⟩
    rw [←original_four_best_pair _ (orientation_posDef v vp Oᵀ he)]
    simp [orientation,PriceOfChoosingTwo.orbitKernel]

theorem unrestricted_four_strict (v : Fin 4→ℝ) (vp : ∀ i,0<v i) :
    (3+Real.sqrt 5)/6<rho v 2 := by
  let e := Tuple.sort (fun i => -v i)
  let w := v ∘ e
  have wo : Antitone w := by
    intro i j h
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -v i) h)
  have wp (i) : 0<w i := vp _
  have ordered : PriceOfChoosingTwo.positiveOrderedSpectrum w :=
    ⟨wp,wo (by decide : (0:Fin 4)≤1),wo (by decide : (1:Fin 4)≤2),wo (by decide : (2:Fin 4)≤3)⟩
  rw [←rho_permute v e 2,original_four_ratio w wp]
  exact PriceOfChoosingTwo.normalizedWorst_strict w ordered

theorem unrestricted_four_sharp : C 4 2=(3+Real.sqrt 5)/6 := by
  apply le_antisymm
  · by_contra! gap
    obtain ⟨t,tp,t1,_,upper⟩ := PriceOfChoosingTwo.sharpness_arbitrarily_close
      (C 4 2-(3+Real.sqrt 5)/6) (sub_pos.mpr gap)
    let v := PriceOfChoosingTwo.twoLevelSpectrum t
    have vp := (PriceOfChoosingTwo.twoLevelSpectrum_positive_ordered t tp t1).1
    have lo := universal_C_le_rho (by decide : 2<4) v vp
    rw [original_four_ratio v vp] at lo
    change PriceOfChoosingTwo.normalizedWorst v <
      (3+Real.sqrt 5)/6+(C 4 2-(3+Real.sqrt 5)/6) at upper
    linarith only [lo,upper]
  · apply le_csInf
    · exact ⟨_,fun _ => 1,fun _ => zero_lt_one,rfl⟩
    · rintro _ ⟨v,vp,rfl⟩
      exact (unrestricted_four_strict v vp).le

#print axioms unrestricted_four_sharp
#print axioms unrestricted_four_strict
end
end VolumePaper.PairEnd
