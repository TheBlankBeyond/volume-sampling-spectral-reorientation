import VolumePaper.MultiEndWishartBlockProbability

namespace VolumePaper.MultiEnd
open Finset Matrix Real MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators ENNReal

theorem inverse_trace_rotate {r : ℕ} (Q A : Square r) (hq : Orthogonal Q) :
    (Q*A*Qᵀ)⁻¹.trace=A⁻¹.trace := by
  have qi : Q⁻¹=Qᵀ := Matrix.inv_eq_left_inv hq
  have qj : (Qᵀ)⁻¹=Q := Matrix.inv_eq_right_inv hq
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,qi,qj,←Matrix.mul_assoc,Matrix.trace_mul_cycle,
    show Qᵀ*Q=1 from hq,Matrix.one_mul]

def splitRows {t m k r : ℕ} (e : Fin t⊕Fin m≃Fin r) (z : RMat t k×RMat m k) : RMat r k :=
  (fromRows z.1 z.2).submatrix e.symm id

theorem standard_split_rows {t m k r : ℕ} (e : Fin t⊕Fin m≃Fin r) :
    MeasurePreserving (splitRows (k:=k) e) ((standardArray t k).prod (standardArray m k)) (standardArray r k) := by
  let v := standardCoordinates k
  let join := (measurePreserving_sumPiEquivProdPi (fun _ : Fin t⊕Fin m=>v)).symm
  exact (iid_restrict_labels v e.symm.toEmbedding).comp join

def smallAugmented {r k : ℕ} (W : Square r) (h : ℝ) : Set (RMat k r) := {Z | (W+Zᵀ*Z)⁻¹.trace≤h}

theorem small_augmented_measurable {r k : ℕ} (W : Square r) (h : ℝ) : MeasurableSet (smallAugmented (k:=k) W h) := by
  let F (Z : Fin k→Fin r→ℝ) := W+(Matrix.of Z)ᵀ*(Matrix.of Z)
  apply measurableSet_le (continuous_inverse_trace_measurable F ?_) measurable_const
  apply continuous_pi; intro i; apply continuous_pi; intro j
  change Continuous (fun Z : Fin k→Fin r→ℝ=> W i j+∑a,Z a i*Z a j)
  fun_prop

theorem spectral_block_augmentation {r t m s : ℕ} (e : Fin t⊕Fin m≃Fin r) (Q : Square r) (hq : Orthogonal Q)
    (low : Fin t→ℝ) (ln : ∀i,0≤low i) (D S : Square m) (ds : D*S=1) (W : Square r)
    (base : W=Q*(fromBlocks (diagonal low) 0 0 (D*Dᵀ)).submatrix e.symm e.symm*Qᵀ)
    {c a : ℝ} (cp : 0<c) (ap : 0<a) (gap : a+sqrt t+2*c≤sqrt s) :
    (ENNReal.ofReal (1-exp (-(c^2)/2)))^(2*t)*ENNReal.ofReal (1/2)≤
      standardArray (s+t) r (smallAugmented W (2+(Sᵀ*S).trace+(1+2*(Sᵀ*S).trace)*(t/a^2))) := by
  let k := s+t
  let H := 2+(Sᵀ*S).trace+(1+2*(Sᵀ*S).trace)*(t/a^2)
  let T (z : RMat t k×RMat m k) := (Q*splitRows e z)ᵀ
  have law : MeasurePreserving T ((standardArray t k).prod (standardArray m k)) (standardArray k r) :=
    (transpose_standard_array r k).comp ((gaussian_array_left hq).comp (standard_split_rows e))
  rw [←law.measure_preimage (small_augmented_measurable W H).nullMeasurableSet]
  apply (gaussian_augmentation_block_probability low ln D S ds cp ap gap).trans_eq
  congr 1
  ext z
  change (augmentedBlocks low D z.1 z.2)⁻¹.trace≤H ↔ (W+(T z)ᵀ*(T z))⁻¹.trace≤H
  have mat : W+(T z)ᵀ*(T z)=Q*(augmentedBlocks low D z.1 z.2).submatrix e.symm e.symm*Qᵀ := by
    rw [base]
    dsimp only [T,augmentedBlocks,splitRows]
    rw [transpose_transpose,transpose_mul,transpose_submatrix]
    let M := fromBlocks (diagonal low) 0 0 (D*Dᵀ)
    let V := fromRows z.1 z.2
    change Q*M.submatrix e.symm e.symm*Qᵀ + Q*V.submatrix e.symm id*(Vᵀ.submatrix id e.symm*Qᵀ)=
      Q*(M+V*Vᵀ).submatrix e.symm e.symm*Qᵀ
    rw [show (M+V*Vᵀ).submatrix e.symm e.symm=M.submatrix e.symm e.symm+(V*Vᵀ).submatrix e.symm e.symm from rfl,
      Matrix.mul_add,Matrix.add_mul]
    congr 1
    have reindex : V.submatrix e.symm id*Vᵀ.submatrix id e.symm=(V*Vᵀ).submatrix e.symm e.symm :=
      Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _
    rw [←reindex]
    simp only [Matrix.mul_assoc]
  rw [mat,inverse_trace_rotate _ _ hq,inv_submatrix_equiv]
  have idx (M : Matrix (Fin t⊕Fin m) (Fin t⊕Fin m) ℝ) : (M.submatrix e.symm e.symm).trace=M.trace :=
    e.symm.sum_comp (fun i=>M i i)
  rw [idx]

#print axioms spectral_block_augmentation
end VolumePaper.MultiEnd

