import VolumePaper.PhysicalRidgeTheorem
import VolumePaper.BasisFidelity

namespace VolumePaper.DetFour
open VolumePaper.Model VolumePaper.Ridge Matrix Finset Polynomial
open scoped BigOperators
noncomputable section

/-- Squared physical determinant, allowing arbitrary (also rectangular) row selections. -/
def mass {n d : ℕ} (U : RMat n d) (J : Finset (Fin n)) : ℝ := (gram U J).det

theorem mass_square {n d : ℕ} (U : RMat n d) (J : Finset (Fin n)) (e : J ≃ Fin d) :
    mass U J = ((rows U J).submatrix id e).det ^ 2 := by
  let A : Matrix J J ℝ := (rows U J).submatrix id e
  have hg : gram U J = A * A.transpose := by
    unfold gram A
    rw [transpose_submatrix, submatrix_mul_equiv, submatrix_id_id]
  rw [mass,hg,det_mul,det_transpose,pow_two]

def normalizer {n d : ℕ} (U : RMat n d) : ℝ :=
  ∑ J : Finset (Fin n) with J.card = d, mass U J ^ 2

def samplingMean {n d : ℕ} (U : RMat n d) : ℝ :=
  (∑ J : Finset (Fin n) with J.card = d, mass U J ^ 2 * (gram U J)⁻¹.trace) / normalizer U

theorem normalizer_pos {n d : ℕ} (U : RMat n d) (hU : Parseval U) : 0 < normalizer U := by
  obtain ⟨J,hJ,hp⟩ := ProjectorLimit.parseval_hasBasis U hU
  exact (sq_pos_of_ne_zero hp).trans_le
    (single_le_sum (f := fun S => mass U S ^ 2) (fun _ _ => sq_nonneg _)
      (show J ∈ univ.filter (fun T : Finset (Fin n) => T.card = d) by simp [hJ]))

theorem basisCost_le_samplingMean {n d : ℕ} (U : RMat n d) (hU : Parseval U) :
    basisCost U ≤ samplingMean U := by
  unfold samplingMean
  apply (le_div_iff₀ (normalizer_pos U hU)).2
  rw [normalizer,mul_sum]
  apply sum_le_sum
  intro J hJ
  by_cases hp : mass U J = 0
  · simp [hp]
  have hcost : basisCost U ≤ (gram U J)⁻¹.trace := by
    unfold basisCost
    refine csInf_le ?_ ⟨J,(mem_filter.mp hJ).2,hp,rfl⟩
    exact (Set.finite_range (fun S : Finset (Fin n) => (gram U S)⁻¹.trace)).bddBelow.mono
      (by rintro _ ⟨S,_,_,rfl⟩; exact ⟨S,rfl⟩)
  simpa only [mul_comm (basisCost U)] using mul_le_mul_of_nonneg_left hcost (sq_nonneg (mass U J))

private theorem indicator_product_zero {n : ℕ} (J S : Finset (Fin n)) :
    (∏ i ∈ S, (rowWeight J i).eval 0) = if S ⊆ J then (1:ℝ) else 0 := by
  simp only [rowWeight, eval_add, eval_X, eval_C, zero_add]
  by_cases h : S ⊆ J
  · simp [h, prod_eq_one (fun i hi => if_pos (h hi) : ∀ i ∈ S, (if i ∈ J then (1 : ℝ) else 0) = 1)]
  · obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp h
    simp [h, prod_eq_zero (f := fun k => if k ∈ J then (1:ℝ) else 0) hi
      (show (if i ∈ J then (1:ℝ) else 0) = 0 from if_neg hn)]

private theorem eval_term_zero {n d : ℕ} (U : RMat n d) (J S : Finset (Fin n)) :
    (term U J S).eval 0 = if S ⊆ J then mass U S else 0 := by
  simp only [term, eval_mul, eval_C, eval_prod, indicator_product_zero,mass,mul_ite,mul_one,mul_zero]

private theorem invTrace_cofactor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hd : 0 < Fintype.card ι) (hA : A.det ≠ 0) :
    minorSum (Fintype.card ι - 1) A = A.det * A⁻¹.trace := by
  have hfac : pencilPoly A = Polynomial.C A.det *
      (1 + (X : ℝ[X]) • A⁻¹.map Polynomial.C).det := by
    rw [pencilPoly, (Polynomial.C : ℝ →+* ℝ[X]).map_det, ← det_mul]
    congr 1
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, RingHom.mapMatrix_apply, ← Matrix.map_mul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA)]
    simp
  rw [← pencilPoly_coeff_one A hd, hfac, coeff_C_mul, Matrix.coeff_det_one_add_X_smul_one]

theorem cofactor_loss {n d : ℕ} (U : RMat n d) (hU : Parseval U)
    (J : Finset (Fin n)) (hJ : J.card = d) (hd : 0 < d) :
    mass U J ^ 2 * (gram U J)⁻¹.trace =
      mass U J * ∑ H : Finset (Fin n) with H.card = d-1, if H ⊆ J then mass U H else 0 := by
  by_cases hz : mass U J = 0
  · simp [hz]
  have hc : 0 < Fintype.card J := by simpa [hJ] using hd
  have he := congrArg (Polynomial.eval 0) (frameP_derivative_expansion U hU J hd)
  simp only [frameP_row U J hJ, pencilPoly_derivative_eval _ _ hc, zero_smul,add_zero,
    invTrace_cofactor _ hc hz,eval_finsetSum,eval_term_zero] at he
  change (gram U J).det ^ 2 * _ = (gram U J).det * _
  rw [← he]
  ring

private theorem derivative_extension {n d : ℕ} (U : RMat n d) (H J : Finset (Fin n))
    (hH : H.card+1=d) (hJ : J.card=d) :
    (term U H J).derivative.eval 0 = if H ⊆ J then mass U J else 0 := by
  classical
  have summand (i : Fin n) :
      (∏ j ∈ J.erase i, (rowWeight H j).eval 0) =
      if J.erase i ⊆ H then 1 else 0 := indicator_product_zero H _
  simp only [term,derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C,
    derivative_prod_finset,eval_finsetSum,eval_prod,rowWeight,derivative_add,derivative_X,
    derivative_C,add_zero,mul_one]
  change mass U J * (∑ i ∈ J, ∏ j ∈ J.erase i, (rowWeight H j).eval 0) = _
  simp_rw [summand]
  by_cases hs : H ⊆ J
  · have hcard : (J \ H).card = 1 := by rw [card_sdiff_of_subset hs]; omega
    obtain ⟨i,hi⟩ := card_eq_one.mp hcard
    have himem : i ∈ J \ H := by simp [hi]
    have hij := (mem_sdiff.mp himem).1
    have hih := (mem_sdiff.mp himem).2
    have hdel : J.erase i = H := by
      ext j
      by_cases he : j = i
      · subst j; simp [hih]
      · rw [mem_erase]
        exact ⟨fun ⟨_,hj⟩ => by
          by_contra hn
          have hdiff : j ∈ J \ H := mem_sdiff.mpr ⟨hj,hn⟩
          rw [hi,mem_singleton] at hdiff
          exact he hdiff, fun hj => ⟨he,hs hj⟩⟩
    rw [if_pos hs, sum_eq_single_of_mem i hij]
    · simp [hdel]
    · intro j hj hne
      exact if_neg (fun hbad => hih (hbad (mem_erase.mpr ⟨Ne.symm hne,hij⟩)))
  · rw [if_neg hs]
    have hzero (i) (hi : i ∈ J) : ¬ J.erase i ⊆ H := by
      intro h
      have hcard : H.card ≤ (J.erase i).card := by rw [card_erase_of_mem hi]; omega
      rw [← eq_of_subset_of_card_le h hcard] at hs
      exact hs (erase_subset _ _)
    simp [sum_eq_zero (fun i hi => if_neg (hzero i hi) :
      ∀ i ∈ J, (if J.erase i ⊆ H then (1:ℝ) else 0) = 0)]

/-- The Parseval extension identity for every codimension-one row selection. -/
theorem extension_mass {n d : ℕ} (U : RMat n d) (hU : Parseval U)
    (H : Finset (Fin n)) (hH : H.card+1=d) :
    (∑ J : Finset (Fin n) with J.card=d, if H ⊆ J then mass U J else 0) = mass U H := by
  have hd : 0 < d := by omega
  have he := congrArg (fun P : ℝ[X] => P.derivative.eval 0) (frameP_expansion U hU H)
  simp only [map_sum,eval_finsetSum] at he
  have hder := congrArg (Polynomial.eval 0) (frameP_derivative_expansion U hU H hd)
  simp only [eval_finsetSum,eval_term_zero] at hder
  have hc : H.card = d-1 := by omega
  have hmem : H ∈ univ.filter (fun S : Finset (Fin n) => S.card=d-1) := by simp [hc]
  rw [sum_eq_single_of_mem H hmem] at hder
  · simp only [Subset.rfl,if_true] at hder
    rw [← hder, he]
    apply sum_congr rfl
    intro J hJ
    exact (derivative_extension U H J hH (mem_filter.mp hJ).2).symm
  · intro J hJ hne
    apply if_neg
    intro hs
    exact hne (eq_of_subset_of_card_le hs (by rw [hc, (mem_filter.mp hJ).2]))

/-- Exact loss mean of the ordinary determinant-fourth law, expressed as a
ratio of squared Gram minors at two successive sizes. -/
theorem samplingMean_eq {n d : ℕ} (U : RMat n d) (hU : Parseval U) (hd : 0<d) :
    samplingMean U =
      (∑ H : Finset (Fin n) with H.card = d-1, mass U H ^ 2) / normalizer U := by
  unfold samplingMean
  congr 1
  calc
    _ = ∑ J : Finset (Fin n) with J.card = d,
        mass U J * ∑ H : Finset (Fin n) with H.card=d-1, if H ⊆ J then mass U H else 0 := by
          apply sum_congr rfl
          intro J hJ
          exact cofactor_loss U hU J (mem_filter.mp hJ).2 hd
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro H hH
      have hc := (mem_filter.mp hH).2
      change H.card=d-1 at hc
      have he := extension_mass U hU H (by omega)
      rw [pow_two]
      calc
        _ = (∑ J : Finset (Fin n) with J.card=d, if H ⊆ J then mass U J else 0) * mass U H := by
          rw [sum_mul]
          apply sum_congr rfl
          intro J _
          split_ifs <;> simp
        _ = _ := by rw [he]

end
end VolumePaper.DetFour

