import VolumePaper.MultiEndCosineContrasts
import VolumePaper.MultiEndDirectOrientation
import Mathlib.Data.Matrix.Block

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- The first index is the subtype or contrast, the second is the group. -/
abbrev DirectCells (d N : ℕ) := Fin (d+1) × Fin N

def directSubtypeBasis {N d : ℕ} (P : Square (d+1)) (C : Fin (d+1)→Square N) :
    Matrix (DirectCells d N) (DirectCells d N) ℝ :=
  let s := Equiv.prodComm (Fin (d+1)) (Fin N)
  (blockDiagonal (fun _ : Fin N => P))*(blockDiagonal C).submatrix s s

theorem direct_subtype_basis_orthogonal {d N : ℕ} (P : Square (d+1)) (C : Fin (d+1)→Square N)
    (p : Orthogonal P) (c : ∀j,Orthogonal (C j)) :
    (directSubtypeBasis P C)ᵀ*directSubtypeBasis P C=1 := by
  let s := Equiv.prodComm (Fin (d+1)) (Fin N)
  let B := blockDiagonal (fun _ : Fin N => P)
  let G := (blockDiagonal C).submatrix s s
  have bo : Bᵀ*B=1 := by
    dsimp only [B]
    rw [blockDiagonal_transpose,←blockDiagonal_mul]
    simp only [show Pᵀ*P=1 from p]
    exact blockDiagonal_one
  have co : Gᵀ*G=1 := by
    dsimp only [G]
    rw [transpose_submatrix,submatrix_mul_equiv,blockDiagonal_transpose,←blockDiagonal_mul]
    simp only [show ∀j,(C j)ᵀ*C j=1 from c]
    change (blockDiagonal (1 : Fin (d+1)→Square N)).submatrix s s=1
    rw [blockDiagonal_one,submatrix_one_equiv]
  change (B*G)ᵀ*(B*G)=1
  rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Bᵀ,bo,Matrix.one_mul,co]

theorem direct_subtype_basis_entry {N d : ℕ} (P : Square (d+1)) (C : Fin (d+1)→Square N)
    (a j : Fin (d+1)) (i t : Fin N) :
    directSubtypeBasis P C (a,i) (j,t)=P a j*C j i t := by
  simp [directSubtypeBasis,Matrix.mul_apply,Fintype.sum_prod_type,blockDiagonal_apply,
    Matrix.submatrix_apply,Equiv.prodComm_apply,Prod.swap,ite_mul,mul_ite]

theorem direct_subtype_core {N d : ℕ} (np : 0<N) (w : Fin d→Fin N→ℝ) :
    ∃(P : Square (d+1)) (Q : Fin d→Square N),
      Orthogonal P ∧ (∀a,P a 0=(sqrt (d+1:ℕ))⁻¹) ∧
      (∀a,(d+1:ℕ)*(∑j : Fin d,(P a j.succ)^2)=(d:ℝ)) ∧
      (∀j,Orthogonal (Q j)) ∧ (∀j i,(∑t,w j t*(Q j i t)^2)=(∑t,w j t)/N) ∧
      ∀W : Square N,Orthogonal W →
        let C : Fin (d+1)→Square N := Fin.cons W Q
        (directSubtypeBasis P C)ᵀ*directSubtypeBasis P C=1 ∧
        (∀a i t,directSubtypeBasis P C (a,i) (0,t)=(sqrt (d+1:ℕ))⁻¹*W i t) ∧
        (∀a i (j : Fin d) t,directSubtypeBasis P C (a,i) (j.succ,t)=P a j.succ*Q j i t) := by
  obtain ⟨P,po,pflat,_⟩ := real_flat_group_contrasts (d+1) (Nat.zero_lt_succ d)
  have np' : (0:ℝ)<N := by exact_mod_cast np
  choose Q qo qdiag using fun j => orientation_constant_diagonal (w j) ((∑t,w j t)/N)
    (by field_simp)
  have pz (a : Fin (d+1)) : P a 0=(sqrt (d+1:ℕ))⁻¹ := pflat a
  have pnorm (a : Fin (d+1)) : (d+1:ℕ)*(∑j : Fin d,(P a j.succ)^2)=(d:ℝ) := by
    have unit := congrArg (fun M : Square (d+1) => M a a) (show P*Pᵀ=1 from mul_eq_one_comm.mp po)
    change (∑j,P a j*P a j)=_ at unit
    rw [Fin.sum_univ_succ,pz,←sq,inv_pow,sq_sqrt (by positivity)] at unit
    simp only [Matrix.one_apply_eq,←sq] at unit
    have dp : ((d+1:ℕ):ℝ)≠0 := by positivity
    field_simp [dp] at unit
    push_cast at unit ⊢
    linarith only [unit]
  refine ⟨P,Q,po,pz,pnorm,qo,?_,?_⟩
  · intro j i
    rw [←qdiag j i,pairtail_orient_entry]
    exact sum_congr rfl (fun t _ => by ring)
  · intro W wo
    let C : Fin (d+1)→Square N := Fin.cons W Q
    have co : ∀j,Orthogonal (C j) := Fin.cases wo qo
    refine ⟨direct_subtype_basis_orthogonal P C po co,?_,?_⟩
    · intro a i t;simp [direct_subtype_basis_entry,pz]
    · intro a i j t;simp [direct_subtype_basis_entry]

end VolumePaper.MultiEnd


