import VolumePaper.FrameModel
import Mathlib.Data.Matrix.Block

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

abbrev Cell (h : ℕ) := Fin (h+1) × Fin 3
abbrev CellMat (h : ℕ) := Matrix (Cell h) (Cell h) ℝ

private def modeMix {h : ℕ} (Q : Square 3) (j : Fin (h+1)) : Square 3 :=
  if j=0 then Q else 1

/-- Orthogonal change of basis which rotates the three distinguished modes
and applies a fixed within-group basis independently on every physical group. -/
def primaryBasis {h : ℕ} (H : Square (h+1)) (Q : Square 3) : CellMat h :=
  let s := Equiv.prodComm (Fin (h+1)) (Fin 3)
  (blockDiagonal (fun _ : Fin 3 => H))*(blockDiagonal (modeMix (h:=h) Q)).submatrix s s

theorem primary_basis_orthogonal {h : ℕ} (H : Square (h+1)) (Q : Square 3)
    (hH : Orthogonal H) (hQ : Orthogonal Q) :
    (primaryBasis H Q)ᵀ*primaryBasis H Q=1 := by
  let s := Equiv.prodComm (Fin (h+1)) (Fin 3)
  let B : CellMat h := blockDiagonal (fun _ : Fin 3 => H)
  let C : CellMat h := (blockDiagonal (modeMix (h:=h) Q)).submatrix s s
  have HB : Bᵀ*B=1 := by
    rw [show B=blockDiagonal (fun _ : Fin 3 => H) from rfl,blockDiagonal_transpose,←blockDiagonal_mul]
    simp only [show Hᵀ*H=1 from hH]
    exact blockDiagonal_one
  have hm (j : Fin (h+1)) : (modeMix Q j)ᵀ*(modeMix Q j)=1 := by
    by_cases hj : j=0 <;> simp [modeMix,hj,show Qᵀ*Q=1 from hQ]
  have HC : Cᵀ*C=1 := by
    dsimp only [C]
    rw [transpose_submatrix,submatrix_mul_equiv,blockDiagonal_transpose,←blockDiagonal_mul]
    simp only [hm]
    change (blockDiagonal (1 : Fin (h+1) → Square 3)).submatrix s s=1
    rw [blockDiagonal_one,submatrix_one_equiv]
  change (B*C)ᵀ*(B*C)=1
  rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Bᵀ,HB,Matrix.one_mul,HC]

theorem primary_basis_entry {h : ℕ} (H : Square (h+1)) (Q : Square 3)
    (i j : Fin (h+1)) (g k : Fin 3) :
    primaryBasis H Q (i,g) (j,k)=H i j*(if j=0 then Q g k else if g=k then 1 else 0) := by
  simp only [primaryBasis,Matrix.mul_apply,Fintype.sum_prod_type,blockDiagonal_apply,
    Matrix.submatrix_apply,Equiv.prodComm_apply,Prod.swap,ite_mul,mul_ite,zero_mul,mul_zero]
  by_cases hj : j=0 <;> simp [modeMix,hj,Matrix.one_apply,mul_ite]

end VolumePaper.PairEnd
