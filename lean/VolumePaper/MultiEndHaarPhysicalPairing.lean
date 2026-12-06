import VolumePaper.MultiEndHaarPairingRate
import VolumePaper.MultiEndHaarRectangularDual

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators ENNReal

theorem weighted_rotated_eigenbasis {N : ℕ} (w a : Fin N→ℝ) (M : Square N)
    (V : RealOrthogonal N) (dec : M=V.val*diagonal a*V.valᵀ) (O : RealOrthogonal N) :
    weightedGram w (O.valᵀ*M*O.val)=pairedTrace a w (O⁻¹*V) := by
  let P := O⁻¹*V
  have eq : O.valᵀ*M*O.val=P.val*diagonal a*P.valᵀ := by
    change O.valᵀ*M*O.val=(O.valᵀ*V.val)*diagonal a*(O.valᵀ*V.val)ᵀ
    rw [dec]; simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc]
  rw [eq]
  change (∑i,w i*(∑j,(P.val*diagonal a) i j*P.val i j))=∑j,a j*∑i,w i*(P.val i j)^2
  simp only [Matrix.mul_diagonal,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro i _
  ring

/-- The Haar lower tail is valid for the actual inverses of any fixed
physical minor after diagonalizing their covariance. -/
theorem rotated_covariance_pairing_bound (s L : ℕ) (lp : 0<L) (w : Fin (s+L)→ℝ)
    (M : Square (s+L)) (ps : M.PosSemidef) {m c δ : ℝ} (mp : 0<m) (cp : 0<c)
    (dp : 0<δ) (ds : δ<1) (wn : ∀i,0≤w i) (wc : ∀i,w i≤c)
    (mc : ∀i,ps.isHermitian.eigenvalues i≤m) (mass : 0<∑i,w i)
    (rank : (L:ℝ)*m≤(δ/2)*M.trace) :
    let N := s+L
    ENNReal.ofReal (δ/4)*orthogonalHaar N
      {O | weightedGram w (O.valᵀ*M*O.val)≤((1-δ)*(∑i,w i)/N)*M.trace} ≤
      (N.choose L : ℝ≥0∞)*ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*∑i,w i))) := by
  let N := s+L
  let V : RealOrthogonal N := ps.isHermitian.eigenvectorUnitary
  let a := ps.isHermitian.eigenvalues
  have dec : M=V.val*diagonal a*V.valᵀ := by simpa [V,a] using ps.isHermitian.spectral_theorem
  have tr : M.trace=∑i,a i := by
    rw [dec,trace_mul_cycle,show V.valᵀ*V.val=1 from V.property.1,Matrix.one_mul,trace_diagonal]
  let K := {P : RealOrthogonal N | pairedTrace a w P≤((1-δ)*(∑i,w i)/N)*M.trace}
  have mk : MeasurableSet K := by
    apply measurableSet_le _ measurable_const
    let F (O : Fin N→Fin N→ℝ) := ∑j,a j*∑i,w i*(O i j)^2
    have mf : Measurable F := by dsimp only [F]; fun_prop
    exact mf.comp measurable_subtype_coe
  have law := (measurePreserving_mul_right (orthogonalHaar N) V).comp (orthogonal_haar_inversion N)
  have e := law.measure_preimage mk.nullMeasurableSet
  change orthogonalHaar N {O | pairedTrace a w (O⁻¹*V)≤_}=orthogonalHaar N K at e
  simp_rw [weighted_rotated_eigenbasis w a M V dec]
  rw [e]
  dsimp only [K]
  rw [tr] at rank ⊢
  exact haar_anisotropic_pairing_lower s L lp a w mp cp dp ds ps.eigenvalues_nonneg wn mc wc mass rank

#print axioms rotated_covariance_pairing_bound
end VolumePaper.MultiEnd
