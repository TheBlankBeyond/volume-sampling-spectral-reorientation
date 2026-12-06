import VolumePaper.PairEndPrimary
import VolumePaper.PairEndHartleyDiagonal

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model Hartley
open scoped BigOperators

def cellWeights {h : ℕ} (a : Fin 3 → ℝ) (b : Fin 3 → Fin h → ℝ) (x : Cell h) : ℝ :=
  Fin.cases (a x.2) (b x.2) x.1

def primaryCov {h : ℕ} (H : Square (h+1)) (Q : Square 3) (a : Fin 3 → ℝ) (b : Fin 3 → Fin h → ℝ) :
    CellMat h := primaryBasis H Q * diagonal (cellWeights a b) * (primaryBasis H Q)ᵀ

/-- Exact core covariance between distinct groups. Within a group the only
extra contribution comes from the assigned diffuse columns of its basis. -/
theorem primary_cov_entry {h : ℕ} (H : Square (h+1)) (Q : Square 3) (a : Fin 3 → ℝ)
    (b : Fin 3 → Fin h → ℝ) (i j : Fin (h+1)) (g k : Fin 3) :
    primaryCov H Q a b (i,g) (j,k)=H i 0*H j 0*orientation a Q g k+
      if g=k then ∑l,H i l.succ*b g l*H j l.succ else 0 := by
  rw [primaryCov,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,
    primary_basis_entry,Fin.succ_ne_zero,if_true,if_false,
    cellWeights,Fin.cases_zero,Fin.cases_succ]
  have h₀ : ∑v : Fin 3,H i 0*Q g v*a v*(H j 0*Q k v)=H i 0*H j 0*orientation a Q g k := by
    rw [orientation,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply,mul_sum]
    exact sum_congr rfl (fun v _ => by ring)
  rw [h₀]
  by_cases hk : g=k
  · subst k; simp [mul_ite,ite_mul]
  · simp [hk,mul_ite,ite_mul]

theorem odd_basis_constant (h : ℕ) (i : Fin (2*h+1)) :
    oddBasis h i 0=1/Real.sqrt (2*h+1:ℕ) := by simp [oddBasis,mode]

theorem primary_cross_scaled (h : ℕ) (Q : Square 3) (a : Fin 3 → ℝ)
    (b : Fin 3 → Fin (2*h) → ℝ) (i j : Fin (2*h+1)) (g k : Fin 3) (hg : g≠k) :
    ((2*h+1:ℕ):ℝ)*primaryCov (oddBasis h) Q a b (i,g) (j,k)=orientation a Q g k := by
  rw [primary_cov_entry,if_neg hg,add_zero,odd_basis_constant,odd_basis_constant]
  have hh : 0<((2*h+1:ℕ):ℝ) := by positivity
  rw [div_mul_div_comm,Real.mul_self_sqrt hh.le]
  field_simp

theorem primary_diagonal_control (h : ℕ) (Q : Square 3) (a : Fin 3 → ℝ)
    (u : Fin 3 → ℕ → ℝ) (hu : ∀g,Antitone (u g)) (i : Fin (2*h+1)) (g : Fin 3) :
    |((2*h+1:ℕ):ℝ)*primaryCov (oddBasis h) Q a (fun g j => u g j) (i,g) (i,g)-
      (orientation a Q g g+∑j : Fin (2*h+1),bulkWeight (u g) j)| ≤ u g 0-u g (2*h) := by
  rw [primary_cov_entry,if_pos rfl,mul_add,odd_basis_constant]
  have hh : 0<((2*h+1:ℕ):ℝ) := by positivity
  rw [div_mul_div_comm,Real.mul_self_sqrt hh.le]
  have h₀ : ((2*h+1:ℕ):ℝ)*(1*1/((2*h+1:ℕ):ℝ)*orientation a Q g g)=orientation a Q g g := by field_simp
  rw [h₀]
  have hh' := odd_basis_bulk_bound h (u g) (hu g) i
  convert hh' using 2
  rw [Fin.sum_univ_succ (f:=fun j : Fin (2*h+1) => bulkWeight (u g) j*(oddBasis h i j)^2)]
  simp only [bulkWeight,Fin.val_zero,if_true,zero_mul,zero_add,Fin.val_succ,Nat.add_one_ne_zero,if_false,Nat.add_sub_cancel]
  have O : ∀ x y : ℝ, x*y*x=y*x^2 := by intros; ring
  simp only [O]
  ring

end VolumePaper.PairEnd
