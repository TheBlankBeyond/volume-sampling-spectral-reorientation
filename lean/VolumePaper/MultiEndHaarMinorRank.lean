import VolumePaper.MultiEndHaarWishartLaw
import VolumePaper.MultiEndWishartPhysicalRowUnion

namespace VolumePaper.MultiEnd
open Matrix MeasureTheory VolumePaper.Model
open scoped BigOperators

/-- Positive definiteness after an arbitrary feature covariance forces
the observed row map itself to have full row rank. -/
theorem positive_row_gram_of_weighted {q r : ℕ} (X : RMat q r) (B : Square r)
    (p : (X*B*Xᵀ).PosDef) : (X*Xᵀ).PosDef := by
  have inj : Function.Injective Xᵀ.mulVec := by
    intro x y eq
    have after := congrArg (fun v=>(X*B)*ᵥv) eq
    dsimp only at after
    rw [mulVec_mulVec,mulVec_mulVec] at after
    have left := congrArg (fun v=>(X*B*Xᵀ)⁻¹*ᵥv) after
    dsimp only at left
    rw [mulVec_mulVec,mulVec_mulVec,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp p.isUnit),
      one_mulVec,one_mulVec] at left
    exact left
  have gr := (Matrix.PosDef.one (n:=Fin r) (R:=ℝ)).conjTranspose_mul_mul_same inj
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,transpose_transpose,Matrix.mul_one] using gr

theorem row_compressed_gram {N r q : ℕ} (f : Fin q ↪ Fin N) (U : RMat N r) (W : Square r) :
    (U*W*Uᵀ).submatrix f f=(U.submatrix f id)*W*(U.submatrix f id)ᵀ := by
  ext i j
  rfl

/-- Every given physical minor of a Haar frame is full row rank almost
surely, including the square minors needed for zero-ridge limits. -/
theorem haar_minor_full_rank (s a q : ℕ) (e : Fin (a+q) ↪ Fin (s+(a+q)))
    (f : Fin q ↪ Fin (s+(a+q))) :
    ∀ᵐ U ∂haarFrame _ _ e, ((U.submatrix f id)*(U.submatrix f id)ᵀ).PosDef := by
  let r := a+q
  let N := s+(a+q)
  let μ := standardArray N r
  let ν := haarFrame N r e
  let row (U : RMat N r) := U.submatrix f id
  let Test := {B : Square N | (B.submatrix f f).det≠0}
  have meas : MeasurableSet Test := by
    let C (B : Fin N→Fin N→ℝ) : Square q := (Matrix.of B).submatrix f f
    have c : Continuous C := by apply continuous_pi; intro i; apply continuous_pi; intro j; exact (continuous_apply (f j)).comp (continuous_apply (f i))
    exact c.matrix_det.measurable (measurableSet_singleton (0:ℝ)).compl
  let Cr (A : RMat N r) := (row A)ᵀ
  have restr : MeasurePreserving Cr μ (standardArray r q) :=
    (transpose_standard_array q r).comp (iid_restrict_labels (standardCoordinates r) f)
  have raw : ∀ᵐ A ∂μ,(A*Aᵀ)∈Test := by
    have ae := restr.quasiMeasurePreserving.ae (gaussian_rectangular_full_rank a q)
    filter_upwards [ae] with A h
    change (((row A)ᵀ)ᵀ*(row A)ᵀ).det≠0 at h
    rw [transpose_transpose] at h
    exact h
  let mixed (p : RMat N r × RMat N r) := p.2*(p.1ᵀ*p.1)*p.2ᵀ
  let cov (A : RMat N r) := A*Aᵀ
  have mc : Measurable cov := by
    apply measurable_pi_iff.mpr; intro i; apply measurable_pi_iff.mpr; intro j
    change Measurable (fun A : Fin N→Fin r→ℝ=>∑k,A i k*A j k)
    fun_prop
  have mm : Measurable mixed := by
    apply measurable_pi_iff.mpr; intro i; apply measurable_pi_iff.mpr; intro j
    change Measurable (fun p : (Fin N→Fin r→ℝ)×(Fin N→Fin r→ℝ)=>
      ∑k,(∑l,p.2 i l*(∑b,p.1 b l*p.1 b k))*p.2 j k)
    fun_prop
  have mapped : ∀ᵐ B ∂μ.map cov, B∈Test := (ae_map_iff mc.aemeasurable meas).mpr raw
  have eq := gaussian_gram_independent_haar_wishart s r e
  change (μ.prod ν).map mixed=μ.map cov at eq
  rw [←eq] at mapped
  have joint := (ae_map_iff mm.aemeasurable meas).mp mapped
  let p (A U : RMat N r) := mixed (A,U)∈Test
  have mtest : MeasurableSet {v : RMat N r×RMat N r | p v.1 v.2} := mm meas
  have pair : ∀ᵐ A ∂μ,∀ᵐ U ∂ν,p A U := (Measure.ae_prod_iff_ae_ae mtest).mp joint
  have fixed := (Measure.ae_ae_comm mtest).mp pair
  filter_upwards [fixed] with U h
  change ∀ᵐ A ∂μ,p A U at h
  obtain ⟨A,test⟩ := h.exists
  have pp : ((row U)*(Aᵀ*A)*(row U)ᵀ).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self A).mul_mul_conjTranspose_same (row U)
  apply positive_row_gram_of_weighted (row U) (Aᵀ*A)
  apply pp.posDef_iff_det_ne_zero.mpr
  exact test

#print axioms haar_minor_full_rank
end VolumePaper.MultiEnd
