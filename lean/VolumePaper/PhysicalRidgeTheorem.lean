import VolumePaper.PhysicalRidgeMinors
import VolumePaper.PhysicalRidgeCounting
import VolumePaper.ProjectorLimit
import Mathlib.Analysis.Calculus.Deriv.Polynomial

namespace VolumePaper.Ridge
open VolumePaper.Model Matrix Finset Polynomial
open scoped BigOperators
noncomputable section

def frameP {n d : ℕ} (U : RMat n d) (J : Finset (Fin n)) : ℝ[X] :=
  pencilPoly ((rows U J).transpose * rows U J)

private theorem pencil_eq_charpoly_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) : pencilPoly A = (-A).charpoly := by
  unfold pencilPoly Matrix.charpoly Matrix.charmatrix
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h, add_comm]

theorem frameP_row {n d : ℕ} (U : RMat n d) (J : Finset (Fin n)) (hJ : J.card = d) :
    frameP U J = pencilPoly (gram U J) := by
  rw [frameP, gram, pencil_eq_charpoly_neg, pencil_eq_charpoly_neg, ← Matrix.neg_mul,
    ← Matrix.mul_neg (rows U J)]
  have hc : Fintype.card (Fin d) ≤ Fintype.card J := by simp [hJ]
  simpa [hJ] using Matrix.charpoly_mul_comm_of_le
    (-(rows U J).transpose) (rows U J) (by simp [hJ])

private theorem minorSum_invTrace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hd : 0 < Fintype.card ι) (hA : A.det ≠ 0) :
    minorSum (Fintype.card ι - 1) A = A.det * A⁻¹.trace := by
  have hfac : pencilPoly A = C A.det *
      (1 + (X : ℝ[X]) • A⁻¹.map C).det := by
    rw [pencilPoly, (C : ℝ →+* ℝ[X]).map_det, ← det_mul]
    congr 1
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, RingHom.mapMatrix_apply, ← Matrix.map_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA)]
    simp
  rw [← pencilPoly_coeff_one A hd, hfac, coeff_C_mul, Matrix.coeff_det_one_add_X_smul_one]

theorem frameP_logDerivative {n d : ℕ} (U : RMat n d) (J : Finset (Fin n))
    (hJ : J.card = d) (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    (frameP U J).derivative.eval t / (frameP U J).eval t = ProjectorLimit.ridgeCost U J t := by
  have hpos := (Matrix.PosDef.one.smul ht).add_posSemidef (ProjectorLimit.gram_posSemidef U J)
  have hcard : 0 < Fintype.card J := by simpa [hJ] using hd
  rw [frameP_row U J hJ, pencilPoly_derivative_eval _ _ hcard, pencilPoly_eval, add_comm (gram U J),
    minorSum_invTrace _ hcard hpos.det_pos.ne', ProjectorLimit.ridgeCost]
  exact mul_div_cancel_left₀ _ hpos.det_pos.ne'

def term {n d : ℕ} (U : RMat n d) (J S : Finset (Fin n)) : ℝ[X] :=
  C (gram U S).det * ∏ i ∈ S, rowWeight J i

private theorem physical_minor {n d : ℕ} (U : RMat n d) (S : Finset (Fin n)) :
    minor (U * U.transpose) S = (gram U S).det := by
  congr 1

private theorem gram_weight_eq {n d : ℕ} (U : RMat n d) (hU : Parseval U)
    (J : Finset (Fin n)) (t : ℝ) :
    U.transpose * diagonal (fun i => (rowWeight J i).eval t) * U =
      (rows U J).transpose * rows U J + t • 1 := by
  ext i j
  have hparse := congrArg (fun A : Square d => A i j) hU
  change (∑ k, U k i * U k j) = (1 : Square d) i j at hparse
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, rowWeight, eval_add, eval_X, eval_C,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← hparse, mul_sum]
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, rows, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_coe_sort J (fun k => U k i * U k j)]
  simp only [mul_add, add_mul,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul, sum_add_distrib, sum_ite_mem,
    univ_inter]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intros
  ring

private theorem weighted_minors {n d : ℕ} (U : RMat n d) (hU : Parseval U)
    (J : Finset (Fin n)) (t : ℝ) (k : ℕ) :
    minorSum k ((rows U J).transpose * rows U J + t • 1) =
      ∑ S : Finset (Fin n) with S.card = k, (term U J S).eval t := by
  rw [← gram_weight_eq U hU J t, minorSum_weighted_gram]
  apply sum_congr rfl
  intro S _
  simp [term, physical_minor, eval_prod, mul_comm]

theorem frameP_expansion {n d : ℕ} (U : RMat n d) (hU : Parseval U)
    (J : Finset (Fin n)) :
    frameP U J = ∑ S : Finset (Fin n) with S.card = d, term U J S := by
  apply Polynomial.funext
  intro t
  rw [frameP, pencilPoly_eval, eval_finsetSum, ← weighted_minors U hU J t d]
  convert (minorSum_top ((rows U J).transpose * rows U J + t • 1)).symm using 2
  exact (Fintype.card_fin d).symm

theorem frameP_derivative_expansion {n d : ℕ} (U : RMat n d) (hU : Parseval U)
    (J : Finset (Fin n)) (hd : 0 < d) :
    (frameP U J).derivative = ∑ S : Finset (Fin n) with S.card = d-1, term U J S := by
  apply Polynomial.funext
  intro t
  rw [frameP, pencilPoly_derivative_eval _ _ (by simpa using hd), eval_finsetSum]
  simpa using weighted_minors U hU J t (d-1)


private theorem term_eval_zero {n d : ℕ} (U : RMat n d) (B S : Finset (Fin n)) :
    (term U B S).eval 0 = if S ⊆ B then (gram U S).det else 0 := by
  classical
  simp only [term, eval_mul, eval_C, eval_prod, rowWeight, eval_add, eval_X, zero_add]
  by_cases h : S ⊆ B
  · simp [h, prod_eq_one (fun i hi => if_pos (h hi) : ∀ i ∈ S, (if i ∈ B then (1 : ℝ) else 0) = 1)]
  · obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
    simp [h, prod_eq_zero (f := fun k => if k ∈ B then (1 : ℝ) else 0) hi (show (if i ∈ B then (1 : ℝ) else 0) = 0 from if_neg hn)]

/-- Cofactor domination on every square selection, including singular selections. -/
theorem basis_cofactor_bound {n d : ℕ} (U : RMat n d) (hU : Parseval U)
    (B : Finset (Fin n)) (hB : B.card = d) (hd : 0 < d) :
    basisCost U * (gram U B).det ≤
      ∑ S : Finset (Fin n) with S.card = d-1, if S ⊆ B then (gram U S).det else 0 := by
  classical
  by_cases h : (gram U B).det = 0
  · rw [h, mul_zero]
    apply sum_nonneg
    intro S _
    split_ifs
    · exact (ProjectorLimit.gram_posSemidef U S).det_nonneg
    · exact le_rfl
  have hb : basisCost U ≤ (gram U B)⁻¹.trace := by
    unfold basisCost
    refine csInf_le ?_ ⟨B,hB,h,rfl⟩
    apply Set.Finite.bddBelow
    exact (Set.finite_range (fun S : Finset (Fin n) => (gram U S)⁻¹.trace)).subset
      (by rintro x ⟨S,_,_,rfl⟩; exact ⟨S,rfl⟩)
  have he := congrArg (Polynomial.eval 0) (frameP_derivative_expansion U hU B hd)
  have hc : 0 < Fintype.card B := by simpa [hB] using hd
  simp only [frameP_row U B hB, pencilPoly_derivative_eval _ _ hc, zero_smul, add_zero,
    minorSum_invTrace _ hc h, eval_finsetSum, term_eval_zero] at he
  rw [← he, mul_comm (gram U B).det]
  exact mul_le_mul_of_nonneg_right hb (ProjectorLimit.gram_posSemidef U B).det_nonneg

/-- Weighted cofactor averaging with the exact sum over possible extra row labels. -/
theorem weighted_basis_bound {n d : ℕ} (U : RMat n d) (hU : Parseval U)
    (hd : 0 < d) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    basisCost U * (∑ B : Finset (Fin n) with B.card = d, (gram U B).det * ∏ i ∈ B, w i) ≤
    ∑ S : Finset (Fin n) with S.card = d-1,
      (gram U S).det * (∏ i ∈ S, w i) * ∑ i ∈ Sᶜ, w i := by
  classical
  let D := (univ : Finset (Finset (Fin n))).filter (fun B => B.card = d)
  let E := (univ : Finset (Finset (Fin n))).filter (fun S => S.card = d-1)
  let p (B : Finset (Fin n)) := ∏ i ∈ B, w i
  change basisCost U * (∑ B ∈ D, (gram U B).det * p B) ≤
    ∑ S ∈ E, (gram U S).det * p S * ∑ i ∈ Sᶜ, w i
  rw [mul_sum]
  calc
    _ ≤ ∑ B ∈ D, (∑ S ∈ E, if S ⊆ B then (gram U S).det else 0) * p B := by
      apply sum_le_sum
      intro B hB
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (basis_cofactor_bound U hU B (mem_filter.mp hB).2 hd)
        (prod_nonneg (fun i _ => hw i))
    _ = ∑ S ∈ E, ∑ B ∈ D, (if S ⊆ B then (gram U S).det else 0) * p B := by
      simp_rw [sum_mul]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro S hS
      have hcard := (mem_filter.mp hS).2
      change S.card = d-1 at hcard
      have he := extension_sum S (d := d) (by omega) w
      change (∑ B ∈ D, if S ⊆ B then p B else 0) = _ at he
      rw [mul_assoc, ← he, mul_sum]
      apply sum_congr rfl
      intro B _
      split_ifs <;> simp


private theorem extension_term {n d : ℕ} (U : RMat n d) (J S : Finset (Fin n))
    (hJ : J.card = d) (hS : S.card + 1 = d) (t : ℝ) :
    (term U J S).eval t * (∑ i ∈ Sᶜ, (rowWeight J i).eval t) =
    (1+((n:ℝ)-2*d+2)*t) * (term U J S).eval t + t*(1+t)*(term U J S).derivative.eval t := by
  let q := ∏ i ∈ S, rowWeight J i
  let w := fun i => (rowWeight J i).eval t
  have htot := S.sum_add_sum_compl w
  rw [show (∑ i, w i) = (n:ℝ)*t + d by simpa [w,hJ] using total_weight J t] at htot
  have hcard : (S.card:ℝ) + 1 = d := by exact_mod_cast hS
  have hbalance := prod_weight_balance J S t
  change t*(1+t)*q.derivative.eval t + q.eval t * (∑ i ∈ S, w i) =
    (S.card:ℝ)*(1+2*t)*q.eval t at hbalance
  simp only [term, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C]
  change _ * q.eval t * (∑ i ∈ Sᶜ, w i) =
    _ * (_ * q.eval t) + _ * (_ * q.derivative.eval t)
  have he : ∑ i ∈ Sᶜ, w i = (n:ℝ)*t + d - (∑ i ∈ S, w i) := by linarith
  rw [he]
  linear_combination (gram U S).det * (-hbalance) -
    (gram U S).det * ((1+2*t)*q.eval t) * hcard

/-- Physical ridge lemma for the determinant of the column Gram pencil on the selected labels. -/
theorem physical_ridge {n d : ℕ} (U : RMat n d) (hU : Parseval U)
    (J : Finset (Fin n)) (hJ : J.card = d) (hd : 0 < d) (t : ℝ) (ht : 0 < t) :
    basisCost U * (frameP U J).eval t ≤
      (1+((n:ℝ)-2*d+2)*t) * (frameP U J).derivative.eval t +
        t*(1+t)*(frameP U J).derivative.derivative.eval t := by
  let w := fun i => (rowWeight J i).eval t
  have hw (i : Fin n) : 0 ≤ w i := by
    by_cases h : i ∈ J <;> simp [w, rowWeight, h] <;> linarith
  have bound := weighted_basis_bound U hU hd w hw
  have hs : ∀ S : Finset (Fin n), (gram U S).det * (∏ i ∈ S, w i) = (term U J S).eval t := by
    intro S
    simp only [term, eval_mul, eval_C, eval_prod, w]
  simp only [hs] at bound
  rw [frameP_derivative_expansion U hU J hd, frameP_expansion U hU J, map_sum,
    eval_finsetSum, eval_finsetSum, eval_finsetSum]
  conv_rhs => rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine bound.trans (le_of_eq (sum_congr rfl ?_))
  intro S hS
  have hcard := (mem_filter.mp hS).2
  exact extension_term U J S hJ (by omega) t


/-- Ordinary volume-sampling bound for the squared inverse Frobenius cost. -/
theorem basisCost_upper {n d : ℕ} (U : RMat n d) (hU : Parseval U)
    (hd : 0 < d) (hdn : d ≤ n) :
    basisCost U ≤ (d:ℝ)*((n:ℝ)-d+1) := by
  classical
  have hzero : (rows U ∅).transpose * rows U ∅ = 0 := by
    ext i j
    simp [Matrix.mul_apply]
  have hf : frameP U ∅ = X^d := by
    unfold frameP
    rw [hzero, pencilPoly]
    simp
  have htop := congrArg (Polynomial.eval 1) (frameP_expansion U hU ∅)
  have hder := congrArg (Polynomial.eval 1) (frameP_derivative_expansion U hU ∅ hd)
  simp [hf, term, rowWeight, eval_finsetSum, derivative_X_pow] at htop hder
  rw [powersetCard_eq_filter, powerset_univ] at htop hder
  have hbound := weighted_basis_bound U hU hd (fun _ => 1) (fun _ => zero_le_one)
  simp only [prod_const_one, mul_one, sum_const, nsmul_eq_mul, mul_one, card_compl,
    Fintype.card_fin] at hbound
  rw [← htop, mul_one] at hbound
  refine hbound.trans_eq ?_
  calc
    _ = (∑ S : Finset (Fin n) with S.card = d-1, (gram U S).det) * ((n:ℝ)-d+1) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro S hS
      have hcard := (mem_filter.mp hS).2
      change S.card = d-1 at hcard
      have he : n-S.card + d = n+1 := by omega
      have hre : ((n-S.card:ℕ):ℝ) + d = n+1 := by exact_mod_cast he
      congr 1
      linarith
    _ = _ := by rw [← hder]


/-- The manuscript inequality with ordinary real derivatives of the physical determinant. -/
theorem physical_ridge_real_pos {n d : ℕ} (U : RMat n d) (hU : Parseval U)
    (J : Finset (Fin n)) (hJ : J.card = d) (hd : 0 < d) (t : ℝ) (ht : 0 < t) :
    let P := fun s : ℝ => (s • (1 : Square d) + (rows U J).transpose * rows U J).det
    basisCost U * P t ≤ (1+((n:ℝ)-2*d+2)*t) * deriv P t +
      t*(1+t)*deriv (deriv P) t := by
  let P := frameP U J
  have hfun : (fun s : ℝ => (s • (1 : Square d) + (rows U J).transpose * rows U J).det) =
      (fun s => P.eval s) := by
    funext s
    dsimp [P, frameP]
    rw [pencilPoly_eval, add_comm]
  dsimp only
  rw [hfun]
  have hder : deriv (fun s : ℝ => P.eval s) = (fun s => P.derivative.eval s) :=
    funext (fun _ => P.deriv)
  rw [hder, Polynomial.deriv]
  change basisCost U * (t • (1 : Square d) + (rows U J).transpose * rows U J).det ≤ _
  rw [add_comm (t • (1 : Square d)), ← pencilPoly_eval]
  exact physical_ridge U hU J hJ hd t ht


theorem frameP_pos {n d : ℕ} (U : RMat n d) (J : Finset (Fin n))
    (hJ : J.card = d) {t : ℝ} (ht : 0 < t) : 0 < (frameP U J).eval t := by
  rw [frameP_row U J hJ, pencilPoly_eval, add_comm]
  exact ((Matrix.PosDef.one.smul ht).add_posSemidef (ProjectorLimit.gram_posSemidef U J)).det_pos

theorem frameP_derivative_nonneg {n d : ℕ} (U : RMat n d) (hU : Parseval U)
    (J : Finset (Fin n)) (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (frameP U J).derivative.eval t := by
  rw [frameP_derivative_expansion U hU J hd, eval_finsetSum]
  apply sum_nonneg
  intro S _
  rw [term, eval_mul, eval_C, eval_prod]
  apply mul_nonneg (ProjectorLimit.gram_posSemidef U S).det_nonneg
  apply prod_nonneg
  intro i _
  by_cases h : i ∈ J <;> simp [rowWeight, h] <;> linarith

theorem basisCost_nonneg {n d : ℕ} (U : RMat n d) : 0 ≤ basisCost U := by
  apply Real.sInf_nonneg
  rintro r ⟨S,_,h,rfl⟩
  rw [ProjectorLimit.inverseTrace_eq U S h]
  exact sum_nonneg (fun i _ => inv_nonneg.mpr ((ProjectorLimit.gram_posSemidef U S).eigenvalues_nonneg i))


/-- Full physical ridge lemma, including the empty frame. -/
theorem physical_ridge_real {n d : ℕ} (U : RMat n d) (hU : Parseval U)
    (J : Finset (Fin n)) (hJ : J.card = d) (t : ℝ) (ht : 0 < t) :
    let P := fun s : ℝ => (s • (1 : Square d) + (rows U J).transpose * rows U J).det
    basisCost U * P t ≤ (1+((n:ℝ)-2*d+2)*t) * deriv P t +
      t*(1+t)*deriv (deriv P) t := by
  cases d with
  | succ d => exact physical_ridge_real_pos U hU J hJ (Nat.zero_lt_succ d) t ht
  | zero =>
    have hb : basisCost U ≤ 0 := by
      unfold basisCost
      refine csInf_le ?_ ⟨∅, rfl, by simp, by simp⟩
      exact (Set.finite_range (fun S : Finset (Fin n) => (gram U S)⁻¹.trace)).bddBelow.mono
        (by rintro x ⟨S,_,_,rfl⟩; exact ⟨S,rfl⟩)
    simpa using hb


/-- For a square physical selection the row and column Gram shifts have the same inverse trace. -/
theorem column_ridge_trace {n d : ℕ} (U : RMat n d) (J : Finset (Fin n))
    (hJ : J.card = d) (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    (t • (1 : Square d) + (rows U J).transpose * rows U J)⁻¹.trace =
      ProjectorLimit.ridgeCost U J t := by
  have hps : ((rows U J).transpose * rows U J).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self (rows U J)
  have hpos := (Matrix.PosDef.one.smul ht).add_posSemidef hps
  rw [← frameP_logDerivative U J hJ hd ht, frameP, pencilPoly_derivative_eval _ _ (by simpa using hd),
    pencilPoly_eval, add_comm ((rows U J).transpose * rows U J), minorSum_invTrace _ (by simpa using hd)
      hpos.det_pos.ne', mul_div_cancel_left₀ _ hpos.det_pos.ne']

end
end VolumePaper.Ridge
