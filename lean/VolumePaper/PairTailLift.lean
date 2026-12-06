import VolumePaper.PairResidual
import VolumePaper.PairTailFull
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace VolumePaper.PairTail
open Matrix Finset VolumePaper.Model
open scoped BigOperators
set_option maxHeartbeats 1600000

private def pick {n : ℕ} (i j : Fin n) : Matrix (Fin 2) (Fin n) ℝ :=
  (1 : Square n).submatrix ![i,j] id

private theorem pick_mul {n : ℕ} {α : Type*} (i j : Fin n) (M : Matrix (Fin n) α ℝ) :
    pick i j * M = M.submatrix ![i,j] id := by
  change (1 : Square n).submatrix ![i,j] (Equiv.refl _) * M = _
  rw [one_submatrix_mul]
  rfl

private theorem mul_pickT {n : ℕ} {α : Type*} (i j : Fin n) (M : Matrix α (Fin n) ℝ) :
    M * (pick i j)ᵀ = M.submatrix id ![i,j] := by
  have h := congrArg Matrix.transpose (pick_mul i j Mᵀ)
  simpa only [transpose_mul,transpose_submatrix,transpose_transpose] using h

/-- A full physical interpolant, identical on the omitted input columns,
majorizes the Schur residual by its total (all-output) variance. -/
theorem residual_le_full_interpolant {n : ℕ} {K : Square n} (hK : K.PosDef)
    (I : Finset (Fin n)) (H : Square n) (hH : H * inclusion Iᶜ = inclusion Iᶜ) :
    residual K I ≤ (H*K*Hᵀ).trace := by
  classical
  let B := inclusion Iᶜ
  have ht : Bᵀ = (1 : Square n).submatrix Subtype.val id := by
    simp [B,inclusion,transpose_submatrix]
  have extract {α : Type} (M : Matrix (Fin n) α ℝ) :
      Bᵀ * M = M.submatrix Subtype.val id := by
    rw [ht]
    change (1 : Square n).submatrix Subtype.val (Equiv.refl _) * M = _
    rw [one_submatrix_mul]
    rfl
  have hb : Bᵀ * B = 1 := by
    rw [extract]
    ext a b
    simp [B,inclusion,Matrix.one_apply]
  have bound := residual_le_lift hK I (Bᵀ*H) (by
    change Bᵀ * H * B = 1
    rw [Matrix.mul_assoc, show H*B=B from hH,hb])
  let W := H*K*Hᵀ
  have wh : W.PosSemidef := hK.posSemidef.mul_mul_conjTranspose_same H
  have comp : Bᵀ*H*K*(Bᵀ*H)ᵀ = Bᵀ*W*B := by
    simp only [W,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  rw [comp] at bound
  refine bound.trans ?_
  have m : Bᵀ*W*B = principal W Iᶜ := by
    rw [extract]
    change W.submatrix Subtype.val id * (1 : Square n).submatrix (Equiv.refl _) Subtype.val = _
    rw [mul_submatrix_one]
    rfl
  rw [m]
  change (∑ i : ↥Iᶜ, W i i) ≤ ∑ i, W i i
  calc
    _ = ∑ i ∈ Iᶜ, W i i := Finset.sum_attach Iᶜ (fun i => W i i)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => wh.diag_nonneg)

/-- The interpolation map on the physical label pair, with its exact full
error expressed by the two-by-two entries of the actual tail covariance. -/
theorem residual_pair_formula_bound {n : ℕ} {K T : Square n} (hK : K.PosDef)
    (U : RMat n 2) (D : Square 2) (hdec : K = U*D*Uᵀ + T)
    (hU : Parseval U) (hT : Tᵀ = T) (hTU : T*U=0)
    (i j : Fin n)
    (hd : U i 0 * U j 1 - U i 1 * U j 0 ≠ 0) :
    residual K {i,j} ≤ T.trace +
      ((U j 0^2+U j 1^2)*T i i + (U i 0^2+U i 1^2)*T j j
         - 2*(U i 0*U j 0+U i 1*U j 1)*T i j) /
           (U i 0*U j 1-U i 1*U j 0)^2 := by
  classical
  let s := U i 0 * U j 1 - U i 1 * U j 0
  let C : Square 2 := !![U j 1 / s, -U i 1 / s; -U j 0 / s, U i 0 / s]
  let R := pick i j
  let I : Finset (Fin n) := {i,j}
  let H := (1 : Square n) - U*C*R
  have hs0 : s ≠ 0 := hd
  have hc : C*(R*U) = 1 := by
    rw [show R*U = _ from pick_mul i j U]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply,Fin.sum_univ_two,submatrix_apply,id_eq] <;>
      simp [C] <;> field_simp [hs0] <;> dsimp [s] <;> ring
  have hu : H*U=0 := by
    simp only [H,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hc,Matrix.mul_one,sub_self]
  have rb : R*inclusion Iᶜ=0 := by
    rw [show R*inclusion Iᶜ = _ from pick_mul i j _]
    ext a b
    have he := Finset.mem_compl.mp b.property
    have hbi : i ≠ b.val := fun h => he (by simp [I,← h])
    have hbj : j ≠ b.val := fun h => he (by simp [I,← h])
    fin_cases a <;> simp [inclusion,Matrix.one_apply,hbi,hbj]
  have bound := residual_le_full_interpolant hK I H (by
    simp only [H,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,rb,Matrix.mul_zero,sub_zero])
  have onlyT : H*K*Hᵀ = H*T*Hᵀ := by
    rw [hdec,Matrix.mul_add,← Matrix.mul_assoc H,← Matrix.mul_assoc H,hu,
      Matrix.zero_mul,Matrix.zero_mul,zero_add]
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
  have block : R*T*Rᵀ = T.submatrix ![i,j] ![i,j] := by
    rw [show R*T = _ from pick_mul i j T,show R=pick i j from rfl,mul_pickT]
    rfl
  have hs : T j i = T i j := congrFun (congrFun hT i) j
  rw [onlyT,expand,block] at bound
  refine bound.trans_eq ?_
  congr 1
  change _ = _ / s^2
  simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.mul_apply,
    transpose_apply,submatrix_apply]
  simp [C,hs]
  field_simp [hs0] <;> ring

end VolumePaper.PairTail
