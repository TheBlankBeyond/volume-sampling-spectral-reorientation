import VolumePaper.ExpansionCompletion

namespace VolumePaper.FixedEnd
open Finset Matrix VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators
noncomputable section

/-- Posterior matrix in the finite-spike least-squares problem. Here C maps
observations to head coordinates, A is the head covariance and G is noise. -/
def posteriorError {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (G : Matrix κ κ ℝ) (X : Matrix κ ι ℝ) (C : Matrix ι κ ℝ) :=
  (1-C*X)*A*(1-C*X)ᵀ + C*G*Cᵀ

private theorem posterior_expand {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (G : Matrix κ κ ℝ) (X : Matrix κ ι ℝ) (C : Matrix ι κ ℝ) :
    posteriorError A G X C =
      A-C*X*A-A*Xᵀ*Cᵀ+C*(G+X*A*Xᵀ)*Cᵀ := by
  simp only [posteriorError,transpose_sub,transpose_mul,transpose_one,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]
  abel

/-- Matrix completion of squares with arbitrary observation noise and observation
rank. Its flat specialization is the finite-spike regression step. -/
theorem posterior_minimum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (G : Matrix κ κ ℝ) (X : Matrix κ ι ℝ) (ha : A.PosDef) (hg : G.PosDef) :
    ∃ C₀ : Matrix ι κ ℝ,
      posteriorError A G X C₀ = (A⁻¹+Xᵀ*G⁻¹*X)⁻¹ ∧
      ∀ C, (posteriorError A G X C - (A⁻¹+Xᵀ*G⁻¹*X)⁻¹).PosSemidef := by
  let Q := G+X*A*Xᵀ
  let C₀ := A*Xᵀ*Q⁻¹
  have hQ : Q.PosDef := hg.add_posSemidef (ha.posSemidef.mul_mul_conjTranspose_same X)
  letI := hQ.isUnit.invertible
  have hAinv : A⁻¹⁻¹=A := Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp ha.isUnit)
  have hGinv : G⁻¹⁻¹=G := Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hg.isUnit)
  have hunit : IsUnit (G⁻¹⁻¹+X*A⁻¹⁻¹*Xᵀ) := by rw [hAinv,hGinv]; exact hQ.isUnit
  have wb := Matrix.add_mul_mul_inv_eq_sub A⁻¹ Xᵀ G⁻¹ X ha.inv.isUnit hg.inv.isUnit hunit
  rw [hAinv,hGinv] at wb
  change (A⁻¹+Xᵀ*G⁻¹*X)⁻¹ = A-C₀*X*A at wb
  have hnormal : C₀*Q=A*Xᵀ := by simp [C₀,Matrix.mul_assoc]
  have hright : Q*C₀ᵀ = X*A := by
    have h := congrArg Matrix.transpose hnormal
    simpa only [transpose_mul,transpose_transpose,
      show Qᵀ=Q from hQ.isHermitian,show Aᵀ=A from ha.isHermitian] using h
  have complete (C : Matrix ι κ ℝ) :
      posteriorError A G X C - (A⁻¹+Xᵀ*G⁻¹*X)⁻¹ = (C-C₀)*Q*(C-C₀)ᵀ := by
    rw [posterior_expand,wb]
    change A-C*X*A-A*Xᵀ*Cᵀ+C*Q*Cᵀ-(A-C₀*X*A) = _
    rw [transpose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,
      hnormal, Matrix.mul_assoc C Q C₀ᵀ, hright, ← Matrix.mul_assoc C X A,
      ← hnormal,Matrix.mul_assoc C₀ Q C₀ᵀ,hright,← Matrix.mul_assoc C₀ X A]
    abel
  refine ⟨C₀,?_,?_⟩
  · exact sub_eq_zero.mp (by simpa only [sub_self,Matrix.zero_mul,Matrix.zero_mul] using complete C₀)
  · intro C
    rw [complete]
    exact hQ.posSemidef.mul_mul_conjTranspose_same _

/-- General physical interpolation bound with inexact head reconstruction.
The residual uses a distinct set of physical labels, including possible singular
principal blocks of T. -/
theorem physical_posterior_bound {n d : ℕ} {K T : Square n} (hK : K.PosDef)
    (U : RMat n d) (D : Square d) (hdec : K = U*D*Uᵀ+T)
    (hU : Parseval U) (hT : Tᵀ=T) (hTU : T*U=0)
    (I : Finset (Fin n)) (C : Matrix (Fin d) I ℝ) :
    residual K I ≤ T.trace+(posteriorError D (principal T I) ((inclusion I)ᵀ*U) C).trace := by
  classical
  let R := (inclusion I)ᵀ
  let H := (1 : Square n)-U*C*R
  have hR : R = (1 : Square n).submatrix Subtype.val id := by
    simp [R,inclusion,transpose_submatrix]
  have extract {α : Type} (M : Matrix (Fin n) α ℝ) :
      R * M = M.submatrix Subtype.val id := by
    rw [hR]
    change (1 : Square n).submatrix Subtype.val (Equiv.refl _) * M = _
    rw [one_submatrix_mul]
    rfl
  let E := (1 : Square d)-C*(R*U)
  have hu : H*U=U*E := by
    simp only [H,E,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul,Matrix.mul_assoc]
  have rb : R*inclusion Iᶜ=0 := by
    rw [extract (inclusion Iᶜ)]
    ext a b
    have hab : (a : Fin n) ≠ (b : Fin n) := by
      intro eq
      exact (Finset.mem_compl.mp b.property) (eq ▸ a.property)
    simp [inclusion,hab]
  have bound := residual_le_full_interpolant hK I H (by
    simp only [H,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,rb,Matrix.mul_zero,sub_zero])
  have full : H*K*Hᵀ = U*(E*D*Eᵀ)*Uᵀ + H*T*Hᵀ := by
    rw [hdec,Matrix.mul_add,Matrix.add_mul]
    congr 1
    calc
      _ = (H*U)*D*(H*U)ᵀ := by simp only [transpose_mul,Matrix.mul_assoc]
      _ = _ := by rw [hu]; simp only [transpose_mul,Matrix.mul_assoc]
  have headTrace : (U*(E*D*Eᵀ)*Uᵀ).trace = (E*D*Eᵀ).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, show Uᵀ*U=1 from hU, Matrix.one_mul]
  let V := U*C*R
  have tv : Vᵀ = Rᵀ*Cᵀ*Uᵀ := by simp only [V,transpose_mul,Matrix.mul_assoc]
  have ut : Uᵀ*T=0 := by
    have t := congrArg Matrix.transpose hTU
    simpa only [transpose_mul,hT,transpose_zero] using t
  have cross₁ : (V*T).trace=0 := by
    change (U*C*R*T).trace=0
    rw [show U*C*R*T = U*(C*R*T) by simp only [Matrix.mul_assoc], trace_mul_comm]
    simp only [Matrix.mul_assoc,hTU,Matrix.mul_zero,trace_zero]
  have cross₂ : (T*Vᵀ).trace=0 := by
    rw [tv,show T*(Rᵀ*Cᵀ*Uᵀ)=(T*(Rᵀ*Cᵀ))*Uᵀ by simp only [Matrix.mul_assoc],
      trace_mul_comm,← Matrix.mul_assoc,ut,Matrix.zero_mul,trace_zero]
  have quad : (V*T*Vᵀ).trace = (C*(R*T*Rᵀ)*Cᵀ).trace := by
    rw [tv]
    change ((U*C*R)*T*(Rᵀ*Cᵀ*Uᵀ)).trace = _
    rw [show U*C*R*T*(Rᵀ*Cᵀ*Uᵀ)=(U*(C*(R*T*Rᵀ)*Cᵀ))*Uᵀ by simp only [Matrix.mul_assoc],
      trace_mul_comm,← Matrix.mul_assoc,show Uᵀ*U=1 from hU,one_mul]
  have expand : (H*T*Hᵀ).trace = T.trace+(C*(R*T*Rᵀ)*Cᵀ).trace := by
    change (((1:Square n)-V)*T*((1:Square n)-V)ᵀ).trace=_
    rw [transpose_sub,transpose_one,Matrix.sub_mul,one_mul,Matrix.mul_sub,mul_one,
      Matrix.sub_mul,trace_sub,trace_sub,trace_sub,cross₁,cross₂,quad]
    ring
  have block : R*T*Rᵀ = principal T I := by
    rw [extract T, hR, transpose_submatrix, transpose_one]
    change T.submatrix Subtype.val id * (1 : Square n).submatrix (Equiv.refl _) Subtype.val = _
    rw [mul_submatrix_one]
    rfl
  rw [full,trace_add,headTrace,expand,block] at bound
  change residual K I ≤ T.trace+(E*D*Eᵀ+C*principal T I*Cᵀ).trace
  rw [trace_add]
  linarith only [bound]

/-- Comparison of the actual physical residual with a positive majorant for
the selected noise block; the physical noise itself can be singular. -/
theorem physical_spike_upper {n d : ℕ} {K T : Square n} (hK : K.PosDef)
    (U : RMat n d) (A : Square d) (ha : A.PosDef) (hdec : K = U*A*Uᵀ+T)
    (hU : Parseval U) (hT : Tᵀ=T) (hTU : T*U=0) (I : Finset (Fin n))
    (G : Matrix I I ℝ) (hg : G.PosDef) (hgT : (G-principal T I).PosSemidef) :
    let X := (inclusion I)ᵀ*U
    residual K I ≤ T.trace + (A⁻¹+Xᵀ*G⁻¹*X)⁻¹.trace := by
  let X := (inclusion I)ᵀ*U
  obtain ⟨C,hC,_⟩ := posterior_minimum A G X ha hg
  have B := physical_posterior_bound hK U A hdec hU hT hTU I C
  have cmp := (hgT.mul_mul_conjTranspose_same C).trace_nonneg
  change 0 ≤ (C*(G-principal T I)*Cᵀ).trace at cmp
  rw [Matrix.mul_sub,Matrix.sub_mul,trace_sub] at cmp
  change residual K I ≤ T.trace + (A⁻¹+Xᵀ*G⁻¹*X)⁻¹.trace
  rw [← hC]
  unfold posteriorError at B ⊢
  rw [trace_add] at B ⊢
  linarith only [B,cmp]

end
end VolumePaper.FixedEnd

