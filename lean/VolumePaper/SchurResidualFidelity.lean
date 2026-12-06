import VolumePaper.PairResidual

namespace VolumePaper.PairTail
open VolumePaper.Model Matrix Finset

private theorem select_right {n : ℕ} {ι : Type*} (A : Matrix ι (Fin n) ℝ)
    (J : Finset (Fin n)) :
    A * inclusion J = A.submatrix id Subtype.val := by
  simpa [inclusion] using
    (mul_submatrix_one (Equiv.refl (Fin n)) (Subtype.val : J → Fin n) A)

private theorem select_left {n : ℕ} {ι : Type*} (A : Matrix (Fin n) ι ℝ)
    (J : Finset (Fin n)) :
    (inclusion J)ᵀ * A = A.submatrix Subtype.val id := by
  simpa [inclusion, transpose_submatrix] using
    (one_submatrix_mul (Subtype.val : J → Fin n) (Equiv.refl (Fin n)) A)

private theorem embedding_partition {n : ℕ} (I : Finset (Fin n)) :
    inclusion I * (inclusion I)ᵀ + inclusion Iᶜ * (inclusion Iᶜ)ᵀ = (1 : Square n) := by
  classical
  ext i j
  let f (k : Fin n) := ((if i=k then 1 else 0):ℝ)*(if j=k then 1 else 0)
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, inclusion,
    submatrix_apply, id_eq, Matrix.one_apply]
  change (∑ a : ↥I, f a.val) + (∑ a : ↥(Iᶜ : Finset (Fin n)), f a.val) =
    (if i=j then 1 else 0)
  rw [Finset.sum_coe_sort I f, Finset.sum_coe_sort Iᶜ f, Finset.sum_add_sum_compl]
  by_cases h : i=j
  · subst j
    simp [f, eq_comm (b := i)]
  · have e (k : Fin n) : ((if i = k then 1 else 0):ℝ) * (if j=k then 1 else 0) = 0 := by
      split <;> split <;> simp_all
    simp [h,show ∀ k, f k=0 from e]

theorem schur_trace_eq_residual {n : ℕ} (K : Square n) (hK : K.PosDef)
    (I : Finset (Fin n)) :
    (K - K.submatrix id (Subtype.val : I → Fin n) * (principal K I)⁻¹ *
      K.submatrix (Subtype.val : I → Fin n) id).trace = residual K I := by
  let S := inclusion I
  let J := inclusion Iᶜ
  let Q := principal K I
  let P := principal K⁻¹ Iᶜ
  let M := K - K*S*Q⁻¹*Sᵀ*K
  have hQ : Q.PosDef := hK.submatrix Subtype.val_injective
  have hP : P.PosDef := hK.inv.submatrix Subtype.val_injective
  have hSS : Sᵀ*K*S=Q := by rw [select_left,select_right]; rfl
  have hJJ : Jᵀ*K⁻¹*J=P := by rw [select_left,select_right]; rfl
  have hSJ : Sᵀ*J=0 := by
    rw [select_left]
    ext i j
    have hne : i.val ≠ j.val := fun h => (mem_compl.mp j.property) (h ▸ i.property)
    simp [J,inclusion,Matrix.one_apply,hne]
  have hI : Jᵀ*J=1 := by
    rw [select_left]
    ext i j
    simp [J,inclusion,Matrix.one_apply,Subtype.coe_inj]
  have hM : M*S=0 := by
    dsimp only [M]
    rw [Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Sᵀ K S, hSS,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit),
      Matrix.mul_one, sub_self]
  have pow : M*J*Jᵀ=M := by
    have H := congrArg (fun A : Square n => M*A) (embedding_partition I)
    change M*(S*Sᵀ+J*Jᵀ) = M*1 at H
    rw [Matrix.mul_add, ← Matrix.mul_assoc M, hM, Matrix.zero_mul, zero_add,
      Matrix.mul_one, ← Matrix.mul_assoc M] at H
    exact H
  have hT : (Jᵀ*M*J)*P=1 := by
    have hX : M*K⁻¹=1-K*S*Q⁻¹*Sᵀ := by
      dsimp [M]
      have hu := (Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit
      rw [Matrix.sub_mul, Matrix.mul_nonsing_inv _ hu,
        Matrix.mul_assoc _ K K⁻¹, Matrix.mul_nonsing_inv _ hu,
        Matrix.mul_one]
    calc
      (Jᵀ*M*J)*P = Jᵀ*(M*J*Jᵀ)*(K⁻¹*J) := by rw [← hJJ]; simp only [Matrix.mul_assoc]
      _ = Jᵀ*((M*K⁻¹)*J) := by rw [pow]; simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [hX,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc _ Sᵀ J,
          hSJ, Matrix.mul_zero, sub_zero, hI]
  have hi : Jᵀ*M*J=P⁻¹ := (Matrix.inv_eq_left_inv hT).symm
  have htr : M.trace=(Jᵀ*M*J).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    rw [pow]
  rw [residual, ← show P = principal K⁻¹ Iᶜ from rfl, ← hi, ← htr]
  congr 1
  unfold M
  rw [← select_right K I, ← select_left K I]
  simp only [Matrix.mul_assoc]
  rfl

end VolumePaper.PairTail
