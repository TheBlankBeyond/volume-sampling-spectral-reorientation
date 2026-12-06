import VolumePaper.ExpansionCompletion
import VolumePaper.CSSFittedTailBound
import VolumePaper.GrowingHeadRankOne

namespace VolumePaper.ExpansionSpectralMean
open Finset Matrix VolumePaper.Model VolumePaper.PairTail
noncomputable section

theorem rectangular_gram_cap {n m : ℕ} (Z : RMat n m) {M : ℝ} (hM : 0≤M)
    (cap : (M • (1 : Square m)-Zᵀ*Z).PosSemidef) :
    (M • (1 : Square n)-Z*Zᵀ).PosSemidef := by
  have hcol (v : Fin m → ℝ) : form (Zᵀ*Z) v v≤M*dot v v := by
    have h := cap.dotProduct_mulVec_nonneg v
    simp only [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,sub_nonneg] at h
    simpa [form,dot,dotProduct,mulVec,mul_sum] using h
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (((Matrix.PosDef.one : (1 : Square n).PosDef).posSemidef.smul hM).isHermitian.sub
      (posSemidef_self_mul_conjTranspose Z).isHermitian) ?_
  intro v
  have t := VolumePaper.CSSEnd.gram_cap_on_rows Z M hM hcol v
  simp only [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,sub_nonneg]
  simpa [form,dot,dotProduct,mulVec,mul_sum] using t

/-- Actual Schur residual for the distinct labels of a physical weighted
head basis. The same weights are used to bound its weighted tail. -/
theorem weighted_selected_residual {n k m : ℕ} (K : Square n) (hK : K.PosDef)
    (U : RMat n k) (hU : Parseval U) (Z : RMat n m) (D : Square k)
    (hdec : K=U*D*Uᵀ+Z*Zᵀ) (orth : Zᵀ*U=0)
    (I : Finset (Fin n)) (e : Fin k ≃ I) (p : Fin n → ℝ) {M : ℝ} (hM : 0≤M)
    (cap : (M • (1 : Square m)-
      (Zᵀ*diagonal p*Z)).PosSemidef) (hp : ∀ i,0≤p i) :
    let f := (Subtype.val : I → Fin n) ∘ e
    let W := diagonal (fun j => Real.sqrt (p (f j)))*U.submatrix f id
    W.det≠0 → residual K I ≤ (Z*Zᵀ).trace+M*(W*Wᵀ)⁻¹.trace := by
  classical
  dsimp only
  let f := (Subtype.val : I → Fin n) ∘ e
  let H := diagonal (fun j => Real.sqrt (p (f j)))
  let W := H*U.submatrix f id
  let S : Matrix (Fin k) I ℝ := (1 : Matrix I I ℝ).submatrix e id
  let C := W⁻¹*H*S
  intro wdet
  change W.det≠0 at wdet
  have select {b : ℕ} (V : RMat n b) : (inclusion I)ᵀ*V=V.submatrix Subtype.val id := by
    rw [show (inclusion I)ᵀ=(1 : Square n).submatrix Subtype.val id by
      simp [inclusion,transpose_submatrix]]
    change (1 : Square n).submatrix Subtype.val (Equiv.refl _) * V = _
    rw [one_submatrix_mul]
    rfl
  have mix {b : ℕ} (V : RMat n b) : S*((inclusion I)ᵀ*V)=V.submatrix f id := by
    rw [select]
    change (1 : Matrix I I ℝ).submatrix e (Equiv.refl _) * V.submatrix Subtype.val id = _
    rw [one_submatrix_mul]
    rfl
  have fit : C*((inclusion I)ᵀ*U)=1 := by
    simp only [C,Matrix.mul_assoc,mix,←show W=H*U.submatrix f id from rfl]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr wdet)
  let T := Z*Zᵀ
  have tU : T*U=0 := by simp [T,Matrix.mul_assoc,orth]
  have tc : principal T I=(Z.submatrix Subtype.val id)*(Z.submatrix Subtype.val id)ᵀ := by
    ext i j
    rfl
  let V := diagonal (fun i => Real.sqrt (p i))*Z
  have hv : Vᵀ*V=Zᵀ*diagonal p*Z := by
    simp only [V,transpose_mul,diagonal_transpose,Matrix.mul_assoc]
    rw [←Matrix.mul_assoc (diagonal _) (diagonal _) Z,diagonal_mul_diagonal]
    simp_rw [Real.mul_self_sqrt (hp _)]
  have vcap : (M • (1 : Square n)-V*Vᵀ).PosSemidef :=
    rectangular_gram_cap V hM (hv.symm ▸ cap)
  have subcap : (M • (1 : Square k)-(V.submatrix f id)*(V.submatrix f id)ᵀ).PosSemidef := by
    have h := vcap.submatrix f
    convert h using 1
    ext a b
    by_cases eq : a=b <;>
      simp [Matrix.one_apply,f,e.injective.eq_iff,eq,Matrix.mul_apply]
  have diag : H*Z.submatrix f id=V.submatrix f id := by ext i j; simp [H,V]
  have coeff : C*(Z.submatrix Subtype.val id)=W⁻¹*V.submatrix f id := by
    rw [←select Z]
    simp only [C,Matrix.mul_assoc,mix,diag]
  have trE : (C*principal T I*Cᵀ).trace =
      (W⁻¹*((V.submatrix f id)*(V.submatrix f id)ᵀ)*(W⁻¹)ᵀ).trace := by
    rw [tc,←Matrix.mul_assoc,Matrix.mul_assoc (C*Z.submatrix Subtype.val id),
      ←transpose_mul,coeff,transpose_mul]
    simp only [Matrix.mul_assoc]
  have trW : ((W⁻¹)*(W⁻¹)ᵀ).trace=(W*Wᵀ)⁻¹.trace := by
    rw [show (W*Wᵀ)⁻¹=(Wᵀ)⁻¹*W⁻¹ from Matrix.mul_inv_rev W Wᵀ]
    rw [←transpose_nonsing_inv,trace_mul_comm]
  have boxed := subcap.mul_mul_conjTranspose_same W⁻¹
  have loss := boxed.trace_nonneg
  simp only [conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,trace_sub,trace_smul,smul_eq_mul] at loss
  rw [trW,←trE] at loss
  exact (VolumePaper.ExpansionCompletion.physical_interpolant hK U D hdec hU (by simp [T,transpose_mul])
    tU I C fit).trans (by linarith only [loss])

#print axioms weighted_selected_residual

end
end VolumePaper.ExpansionSpectralMean
