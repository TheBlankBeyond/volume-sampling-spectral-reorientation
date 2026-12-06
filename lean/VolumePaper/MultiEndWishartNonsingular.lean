import VolumePaper.MultiEndWishartRectangularTrace
import VolumePaper.MultiEndWishartIndependentBound
import Mathlib.LinearAlgebra.Matrix.Block

namespace VolumePaper.MultiEnd
open Finset Matrix Real MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators ENNReal

theorem rectangular_chi_det_ne_zero {s r : ℕ} (d u : Fin r→ℝ) (dp : ∀i,0<d i) :
    ((rectangularChiStair s r d u)ᵀ*rectangularChiStair s r d u).det ≠ 0 := by
  rw [rectangular_chi_gram,Matrix.det_mul,det_transpose]
  apply mul_ne_zero <;> apply ne_of_gt
  all_goals
    rw [Matrix.det_of_upperTriangular (by
      intro i j less
      change j < i at less
      simp [squareChiStair,show i.val≠j.val by omega,show i.val+1≠j.val by omega])]
    apply prod_pos
    intro i _
    simpa [squareChiStair,zeroExtend,i.isLt] using dp i

theorem gaussian_rectangular_full_rank (s r : ℕ) : ∀ᵐ A ∂standardArray (s+r) r,(Aᵀ*A).det≠0 := by
  classical
  let S : Set (RMat (s+r) r) := {A | (Aᵀ*A).det=0}
  have ms : MeasurableSet S := by
    let M (A : Fin (s+r)→Fin r→ℝ) : Square r := (Matrix.of A)ᵀ*(Matrix.of A)
    have g : Continuous M := by
      apply continuous_pi; intro i; apply continuous_pi; intro j
      change Continuous (fun A : Fin (s+r)→Fin r→ℝ=>∑k,A k i*A k j)
      fun_prop
    exact measurableSet_eq_fun g.matrix_det.measurable measurable_const
  have left : leftInvariant S := by
    intro P hp A
    change ((P*A)ᵀ*(P*A)).det=0↔_
    rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Pᵀ P A,show Pᵀ*P=1 from hp,Matrix.one_mul]
    rfl
  have right : axisInvariant S := by
    intro Q hq _ A
    have de := congrArg Matrix.det (show Qᵀ*Q=1 from hq)
    simp only [Matrix.det_mul,det_transpose,det_one] at de
    change ((A*Qᵀ)ᵀ*(A*Qᵀ)).det=0↔(Aᵀ*A).det=0
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc,←Matrix.mul_assoc Aᵀ A Qᵀ]
    simp only [Matrix.det_mul,det_transpose]
    rw [show Q.det*((Aᵀ*A).det*Q.det)=(Q.det*Q.det)*(Aᵀ*A).det by ring,de,one_mul]
  apply ae_iff.mpr
  simp only [not_not]
  change standardArray (s+r) r S=0
  rw [gaussian_bidiagonal_exact_law _ _ S ms left right,chi_event_as_independent_integral]
  have ub := independent_chi_mono_ae (s:=s) (r:=r) (F:=fun d u=>S.indicator (fun _=>1) (rectangularChiStair s r d u))
    (G:=fun _ _=>0) (by
      intro d u dp _
      have out : rectangularChiStair s r d u∉S := rectangular_chi_det_ne_zero d u dp
      change S.indicator (fun _=>1) (rectangularChiStair s r d u)≤(0:ℝ≥0∞)
      rw [Set.indicator_of_notMem out])
  have zero (k : ℕ) : independentChiIntegral s k (fun _ _=>0)=0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [independentChiIntegral,ih]
  exact le_antisymm (ub.trans_eq (zero r)) zero_le

#print axioms gaussian_rectangular_full_rank
end VolumePaper.MultiEnd

