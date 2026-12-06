import VolumePaper.MultiEndGaussianRotations

namespace VolumePaper.MultiEnd
open Matrix Finset MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators

def axisColumn (n : ℕ) (a : ℝ) (i : Fin n) : ℝ := if i.val=0 then a else 0

@[simp] theorem axisColumn_zero {n : ℕ} (a : ℝ) : axisColumn (n+1) a 0=a := rfl
@[simp] theorem axisColumn_succ {n : ℕ} (a : ℝ) (i : Fin n) : axisColumn (n+1) a i.succ=0 := by simp [axisColumn]

theorem gaussian_axis_matrix_all {n : ℕ} (x : Fin n→ℝ) :
    ∃ Q : Square n, Orthogonal Q ∧ Q *ᵥ x=axisColumn n (basisRadius x) := by
  cases n with
  | zero => exact ⟨1,by simp [Orthogonal,Parseval],Subsingleton.elim _ _⟩
  | succ n =>
    obtain ⟨Q,h,align⟩ := gaussian_axis_matrix x
    refine ⟨Q,h,align.trans ?_⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

def guardedBlock {n r : ℕ} (d : ℝ) (b : Fin r→ℝ) (B : RMat n r) : RMat (n+1) (r+1) :=
  prependArrayColumn (axisColumn (n+1) d) (prependArrayRow b B)

def liftRotation {r : ℕ} (Q : Square r) : Square (r+1) := guardedBlock 1 0 Q

@[simp] theorem prependArrayColumn_zero {n r : ℕ} (v : Fin n→ℝ) (B : RMat n r) (i) :
    prependArrayColumn v B i 0=v i := rfl
@[simp] theorem prependArrayColumn_succ {n r : ℕ} (v : Fin n→ℝ) (B : RMat n r) (i j) :
    prependArrayColumn v B i j.succ=B i j := by simp [prependArrayColumn,prependArrayRow,Matrix.transpose_apply]
@[simp] theorem prependArrayRow_zero {n r : ℕ} (v : Fin r→ℝ) (B : RMat n r) :
    prependArrayRow v B 0=v := rfl
@[simp] theorem prependArrayRow_succ {n r : ℕ} (v : Fin r→ℝ) (B : RMat n r) (i) :
    prependArrayRow v B i.succ=B i := by simp [prependArrayRow]

theorem left_prepend_column {n r : ℕ} (P : Square n) (v : Fin n→ℝ) (A : RMat n r) :
    P*prependArrayColumn v A=prependArrayColumn (P*ᵥv) (P*A) := by
  ext i j
  refine Fin.cases ?_ (fun a => ?_) j <;> simp [mul_apply,mulVec,dotProduct]

theorem guarded_left {n r : ℕ} (P : Square n) (d : ℝ) (v : Fin r→ℝ) (A : RMat n r) :
    liftRotation P*guardedBlock d v A=guardedBlock d v (P*A) := by
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
    simp [liftRotation,guardedBlock,mul_apply,Fin.sum_univ_succ]

theorem guarded_right {n r : ℕ} (Q : Square r) (d : ℝ) (v : Fin r→ℝ) (A : RMat n r) :
    guardedBlock d v A*(liftRotation Q)ᵀ=guardedBlock d (Q*ᵥv) (A*Qᵀ) := by
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
    simp [liftRotation,guardedBlock,mul_apply,transpose_apply,Fin.sum_univ_succ,mulVec,dotProduct,mul_comm]

theorem lift_orthogonal {r : ℕ} {Q : Square r} (hq : Orthogonal Q) : Orthogonal (liftRotation Q) := by
  have t : Qᵀ*Q=1 := hq
  have ns (j : Fin r) : (0 : Fin (r+1))≠j.succ := (Fin.succ_ne_zero j).symm
  change (liftRotation Q)ᵀ*liftRotation Q=1
  ext i j
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
    simp [liftRotation,guardedBlock,mul_apply,transpose_apply,Fin.sum_univ_succ,one_apply,ns,Fin.succ_ne_zero]
  simpa [mul_apply,one_apply] using congrFun (congrFun t _) _

theorem measurable_prepend_row {n r : ℕ} (b : Fin r → ℝ) :
    Measurable (fun A : RMat n r => prependArrayRow b A) := by
  exact (prepend_row_standard n r).measurable.comp (measurable_const.prodMk measurable_id)

theorem measurable_prepend_column {n r : ℕ} (b : Fin n → ℝ) :
    Measurable (fun A : RMat n r => prependArrayColumn b A) := by
  exact (prepend_column_standard n r).measurable.comp (measurable_const.prodMk measurable_id)

theorem measurable_guarded {n r : ℕ} (d : ℝ) (b : Fin r→ℝ) :
    Measurable (fun A : RMat n r => guardedBlock d b A) :=
  (measurable_prepend_column _).comp (measurable_prepend_row _)

#print axioms gaussian_axis_matrix_all
#print axioms guarded_right
end VolumePaper.MultiEnd
