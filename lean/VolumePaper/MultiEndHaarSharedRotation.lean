import VolumePaper.MultiEndHaarPhysicalPairing

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators ENNReal

/-- A single genuine real rotation protects every matrix in the finite
prescribed family, with the complete pattern-count cost. -/
theorem shared_anisotropic_rotation {ι : Type*} [Fintype ι] (s L : ℕ) (lp : 0<L)
    (w : Fin (s+L)→ℝ) (A : ι→Square (s+L)) (ps : ∀j,(A j).PosSemidef)
    {m c δ : ℝ} (mp : 0<m) (cp : 0<c) (dp : 0<δ) (ds : δ<1)
    (wn : ∀i,0≤w i) (wc : ∀i,w i≤c) (mc : ∀j i,(ps j).isHermitian.eigenvalues i≤m)
    (mass : 0<∑i,w i) (rank : ∀j,(L:ℝ)*m≤(δ/2)*(A j).trace)
    (budget : (Fintype.card ι:ℝ≥0∞)*(((s+L).choose L : ℝ≥0∞)*
      ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*∑i,w i))))<ENNReal.ofReal (δ/4)) :
    ∃O : RealOrthogonal (s+L),∀j,((1-δ)*(∑i,w i)/(s+L:ℕ))*(A j).trace <
      weightedGram w (O.valᵀ*A j*O.val) := by
  classical
  let N := s+L
  let μ := orthogonalHaar N
  let p := ENNReal.ofReal (δ/4)
  let Z := (N.choose L:ℝ≥0∞)*ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*∑i,w i)))
  let K (j : ι) := {O : RealOrthogonal N | weightedGram w (O.valᵀ*A j*O.val)≤((1-δ)*(∑i,w i)/N)*(A j).trace}
  have one (j) : p*μ (K j)≤Z :=
    rotated_covariance_pairing_bound s L lp w (A j) (ps j) mp cp dp ds wn wc (mc j) mass (rank j)
  have tot : p*μ (⋃j,K j)<p := by
    apply lt_of_le_of_lt _ budget
    apply (mul_le_mul_left' (measure_iUnion_le K) p).trans
    rw [tsum_fintype,mul_sum]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun j _=>one j)
  by_contra! none
  have all : (⋃j,K j)=Set.univ := by
    apply Set.eq_univ_of_forall
    intro O
    obtain ⟨j,hj⟩ := none O
    exact Set.mem_iUnion.mpr ⟨j,hj⟩
  rw [all,measure_univ,mul_one] at tot
  exact (lt_irrefl _ tot)

#print axioms shared_anisotropic_rotation
end VolumePaper.MultiEnd
