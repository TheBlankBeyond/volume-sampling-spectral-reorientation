import VolumePaper.MultiEndDirectSubtypeVariance
import VolumePaper.MultiEndDirectComplement

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators
noncomputable section

theorem direct_weighted_row_cap {q b : ℕ} (C : RMat q b)
    (row : ((1 : Square q)-C*Cᵀ).PosSemidef) (w : Fin b→ℝ) (wn : ∀i,0≤w i)
    {K : ℝ} (kp : 0≤K) (cap : ∀i,w i≤K) :
    let X := C*diagonal (fun i=>sqrt (w i))
    (K • (1 : Square q)-X*Xᵀ).PosSemidef ∧ (K • (1 : Square b)-Xᵀ*X).PosSemidef := by
  let D := diagonal (fun j=>sqrt (w j))
  have dd : D*Dᵀ=diagonal w := by
    rw [show Dᵀ=D from diagonal_transpose _,diagonal_mul_diagonal]
    exact congrArg diagonal (funext (fun i=>mul_self_sqrt (wn i)))
  have dgap : (K • (1 : Square b)-diagonal w).PosSemidef := by
    have eq : K • (1 : Square b)-diagonal w=diagonal (fun i=>K-w i) := by
      ext i j;by_cases h:i=j <;> simp [h,Matrix.one_apply,diagonal_apply]
    rw [eq];exact posSemidef_diagonal_iff.mpr (fun i=>sub_nonneg.mpr (cap i))
  have h := (row.smul kp).add (dgap.mul_mul_conjTranspose_same C)
  change (K • ((1 : Square q)-C*Cᵀ)+C*(K • (1 : Square b)-diagonal w)*Cᵀ).PosSemidef at h
  rw [smul_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    sub_add_sub_cancel,←dd] at h
  have hc : (K • (1 : Square q)-(C*D)*(C*D)ᵀ).PosSemidef := by
    simpa only [transpose_mul,Matrix.mul_assoc] using h
  refine ⟨hc,?_⟩
  have col := VolumePaper.ExpansionSpectralMean.rectangular_gram_cap (C*D)ᵀ kp (by simpa only [transpose_transpose] using hc)
  simpa only [transpose_transpose] using col

theorem direct_complement_weights {N r b q : ℕ} (α : (Fin r⊕Fin b)≃Fin N)
    (O : Square N) (ort : Orthogonal O) (f : Fin q ↪ Fin N)
    (w : Fin b→ℝ) (wn : ∀i,0≤w i) {K : ℝ} (kp : 0≤K) (cap : ∀i,w i≤K) :
    let C := O.submatrix f (fun i=>α (.inr i))
    let X := C*diagonal (fun i=>sqrt (w i))
    (K • (1 : Square q)-X*Xᵀ).PosSemidef ∧ (K • (1 : Square b)-Xᵀ*X).PosSemidef := by
  let R := O.submatrix f (fun i=>α (.inl i))
  let C := O.submatrix f (fun i=>α (.inr i))
  have eq : R*Rᵀ+C*Cᵀ=1 := (direct_complement_rows α O ort
    (O.submatrix id (fun i=>α (.inl i))) (O.submatrix id (fun i=>α (.inr i)))
    (fun _ _=>rfl) (fun _ _=>rfl) f).1
  have diff : 1-C*Cᵀ=R*Rᵀ := by rw [←eq];abel
  exact direct_weighted_row_cap C (diff ▸ posSemidef_self_mul_conjTranspose R) w wn kp cap

end
end VolumePaper.MultiEnd

