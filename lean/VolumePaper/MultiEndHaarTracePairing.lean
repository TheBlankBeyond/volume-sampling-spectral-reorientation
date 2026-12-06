import VolumePaper.MultiEndWeightedHaarComparison
import VolumePaper.MultiEndGaussianWeightedTail
import VolumePaper.MultiEndAnisotropicDirections

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators ENNReal

noncomputable def pairedTrace {N : ℕ} (a w : Fin N→ℝ) (O : RealOrthogonal N) :=
  ∑j,a j*∑i,w i*(O.val i j)^2

/-- Simultaneous control of a prescribed-spectrum trace pairing reduces
to one weighted Gaussian tail and the choice of L distinct axes.
Here L may be a large fixed integer independent of dimension. -/
theorem haar_trace_pairing_block_bound (s L : ℕ) (a w : Fin (s+L)→ℝ)
    (an : ∀i,0≤a i) (wn : ∀i,0≤w i) {m b z H : ℝ} (mp : 0<m) (bp : 0<b)
    (hp : 0<H) (cap : ∀i,a i≤m)
    (rank : b*((L:ℝ)*m)≤(b-z)*(∑i,a i)) :
    let N := s+L
    let p := ENNReal.ofReal (1-((N:ℝ)*(L*b))/H)
    p*orthogonalHaar N {O | pairedTrace a w O≤z*(∑i,a i)} ≤
      (N.choose L : ℝ≥0∞)*standardArray N L {A | weightedGram w (A*Aᵀ)≤H} := by
  classical
  let N := s+L
  let p := ENNReal.ofReal (1-((N:ℝ)*(L*b))/H)
  let F := {O : RealOrthogonal N | pairedTrace a w O≤z*(∑i,a i)}
  let K := {U : RMat N L | (N:ℝ)*weightedGram w (U*Uᵀ)≤(N:ℝ)*(L*b)}
  let I := ↥(physicalRowChoices N L)
  let pick (J : I) (O : RealOrthogonal N) := O.val.submatrix id (physicalRowLabels J)
  have ms : MeasurableSet K := measurableSet_le (measurable_const.mul (measurable_weighted_gram_rows w)) measurable_const
  have sub : F⊆⋃J : I,(pick J) ⁻¹' K := by
    intro O low
    let x (j : Fin N) := ∑i,w i*(O.val i j)^2
    have xn (j) : 0≤x j := sum_nonneg (fun i _=>mul_nonneg (wn i) (sq_nonneg _))
    obtain ⟨J,count,bad⟩ := low_weighted_sum_directions a x an xn cap mp bp rank low
    let S : I := ⟨J,mem_powersetCard.mpr ⟨subset_univ _,count⟩⟩
    apply Set.mem_iUnion.mpr ⟨S,?_⟩
    change (N:ℝ)*weightedGram w ((pick S O)*(pick S O)ᵀ)≤(N:ℝ)*(L*b)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    rw [weighted_gram_rows]
    simp_rw [mul_sum]
    rw [sum_comm]
    have bound := sum_le_sum (s:=univ) (fun j _=>bad (physicalRowLabels S j)
      (((J.equivFin.symm ((finCongr count.symm) j))).property))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using bound
  have comp (J : I) : p*orthogonalHaar N ((pick J) ⁻¹' K)≤
      standardArray N L {A | weightedGram w (A*Aᵀ)≤H} := by
    have law : MeasurePreserving (pick J) (orthogonalHaar N) (haarFrame N L (physicalRowLabels J)) :=
      ⟨measurable_frame_columns _,rfl⟩
    rw [law.measure_preimage ms.nullMeasurableSet]
    exact weighted_haar_block_comparison s L _ w wn hp
  change p*orthogonalHaar N F≤_
  apply (mul_le_mul_left' ((measure_mono sub).trans (measure_iUnion_le _)) p).trans
  rw [tsum_fintype,mul_sum]
  apply (sum_le_sum (s:=univ) (fun J _=>comp J)).trans_eq
  simp [I,physicalRowChoices,N]

#print axioms haar_trace_pairing_block_bound
end VolumePaper.MultiEnd
