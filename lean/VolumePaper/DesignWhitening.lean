import VolumePaper.DesignBasis
import VolumePaper.DesignBarrier

namespace VolumePaper.Design
open VolumePaper.Model Matrix Finset Set
open scoped BigOperators
noncomputable section

private theorem posDef_has_factor {d : ℕ} {G : Square d} (hG : G.PosDef) :
    ∃ R : Square d, IsUnit R ∧ G = Rᵀ * R := by
  let P : Square d := hG.1.eigenvectorUnitary
  let a := hG.1.eigenvalues
  let D := diagonal (fun i => Real.sqrt (a i))
  let R := D*Pᵀ
  have hP : Orthogonal P := Unitary.coe_star_mul_self hG.1.eigenvectorUnitary
  have hP' : P*Pᵀ=1 := Matrix.mul_eq_one_comm.mp hP
  have hD : D*D=diagonal a := by
    dsimp only [D]
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact (pow_two _).symm.trans (Real.sq_sqrt (hG.eigenvalues_pos i).le)
  have huD : IsUnit D := by
    apply (Matrix.isUnit_iff_isUnit_det D).mpr
    rw [isUnit_iff_ne_zero]
    dsimp only [D]
    rw [Matrix.det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => (Real.sqrt_pos.2 (hG.eigenvalues_pos i)).ne'
  have htranspose : Dᵀ=D := Matrix.diagonal_transpose _
  refine ⟨R,huD.mul (Matrix.isUnit_of_left_inverse hP'),?_⟩
  change G=(D*Pᵀ)ᵀ*(D*Pᵀ)
  rw [transpose_mul,transpose_transpose,htranspose,←Matrix.mul_assoc,
    Matrix.mul_assoc P D D,hD]
  exact hG.1.spectral_theorem

private theorem whitening_cost {d : ℕ} (X R : Square d) (hR : IsUnit R)
    {c : ℝ} (hpos : (Rᵀ*R - c • 1).PosSemidef) (hX : X.det≠0) :
    c*(X*Xᵀ)⁻¹.trace ≤
      ((X*R⁻¹)*(X*R⁻¹)ᵀ)⁻¹.trace := by
  have hcomp := hpos.conjTranspose_mul_mul_same X⁻¹
  have H : 0 ≤ ((X⁻¹)ᵀ * (Rᵀ*R - c • 1) * X⁻¹).trace := by
    simpa using hcomp.trace_nonneg
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,Matrix.mul_smul,Matrix.mul_one,
     Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul] at H
  have hx : (X*Xᵀ)⁻¹ = (X⁻¹)ᵀ * X⁻¹ := by
    rw [Matrix.mul_inv_rev,Matrix.transpose_nonsing_inv]
  have hmain : ((X*R⁻¹)*(X*R⁻¹)ᵀ)⁻¹ = (X⁻¹)ᵀ*(Rᵀ*R)*X⁻¹ := by
    rw [Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det R).mp hR),
      Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [hmain,hx]
  exact sub_nonneg.mp H

theorem whitening {n d : ℕ} (W : RMat n d) {c : ℝ} (hc : 0<c)
    (hG : (Wᵀ*W - c • (1 : Square d)).PosDef) :
    ∃ T : Square d, IsUnit T ∧ Parseval (W*T) ∧
      ∀ X : Square d, X.det≠0 →
        c*(X*Xᵀ)⁻¹.trace ≤ ((X*T)*(X*T)ᵀ)⁻¹.trace := by
  have hG' : (Wᵀ*W).PosDef := by
    simpa using hG.add_posSemidef ((Matrix.PosDef.one.smul hc).posSemidef)
  obtain ⟨R,hR,he⟩ := posDef_has_factor hG'
  have hdR := (Matrix.isUnit_iff_isUnit_det R).mp hR
  refine ⟨R⁻¹, Matrix.isUnit_nonsing_inv_iff.mpr hR, ?_, ?_⟩
  · unfold Parseval
    rw [transpose_mul, Matrix.mul_assoc (R⁻¹)ᵀ Wᵀ,
      ←Matrix.mul_assoc Wᵀ W R⁻¹, he,
      Matrix.mul_assoc Rᵀ R R⁻¹,Matrix.mul_nonsing_inv _ hdR,Matrix.mul_one,
      ← Matrix.transpose_mul,Matrix.mul_nonsing_inv _ hdR, Matrix.transpose_one]
  · intro X hX
    rw [he] at hG
    exact whitening_cost X R hR hG.posSemidef hX

theorem isotropic_basis_bound {m n d : ℕ} (hd : 0<d) (hn : d<n)
    {p : Fin m → ℝ} {V : RMat m d} (h : Isotropic p V) :
    (Real.sqrt n-Real.sqrt d)^2 * basisCost V ≤ B n d := by
  obtain ⟨s,hs⟩ := isotropic_multiset hd hn h
  let W := V.submatrix s id
  let c := (Real.sqrt n-Real.sqrt d)^2
  have hc : 0<c := sq_pos_of_pos
    (sub_pos.mpr (Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast hn)))
  obtain ⟨T,hT,hU,hwhite⟩ := whitening W hc hs
  let U := W*T
  have hlow : c*basisCost V ≤ basisCost U := by
    have hbas := ProjectorLimit.parseval_hasBasis U hU
    have hnon : (tupleCosts U).Nonempty := by
      obtain ⟨J,hJ,hdet⟩ := hbas
      rw [tupleCosts_eq_physicalCosts]
      exact ⟨_,J,hJ,hdet,rfl⟩
    change c*basisCost V ≤ sInf (physicalCosts U)
    rw [←tupleCosts_eq_physicalCosts]
    apply le_csInf hnon
    rintro _ ⟨f,hf,rfl⟩
    let X := W.submatrix f id
    have heq : U.submatrix f id = X*T := by
      ext i j
      rfl
    rw [heq] at hf ⊢
    have hX := left_ne_zero_of_mul (by simpa only [Matrix.det_mul] using hf : X.det*T.det≠0)
    have hle : basisCost V ≤ (X*Xᵀ)⁻¹.trace := by
      change sInf (physicalCosts V) ≤ _
      rw [← tupleCosts_eq_physicalCosts]
      apply csInf_le
      · rw [tupleCosts_eq_physicalCosts]
        exact (physicalCosts_finite V).bddBelow
      · exact ⟨s ∘ f,hX,rfl⟩
    exact (mul_le_mul_of_nonneg_left hle hc.le).trans (hwhite X hX)
  exact hlow.trans (le_csSup (ProjectorLimit.basisCost_bddAbove n d) ⟨U,hU,rfl⟩)

end
end VolumePaper.Design
