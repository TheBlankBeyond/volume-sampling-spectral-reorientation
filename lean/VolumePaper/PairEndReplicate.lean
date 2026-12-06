import VolumePaper.PairEndProtector

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

noncomputable def repeatedRows {r d n : ℕ} (U : RMat r d) (b : Fin r → ℕ)
    (E : (Σ i : Fin r, Fin (b i)) ≃ Fin n) : RMat n d :=
  fun q j => U (E.symm q).1 j/Real.sqrt (b (E.symm q).1)

theorem repeated_rows_parseval {r d n : ℕ} (U : RMat r d) (hU : Parseval U)
    (b : Fin r → ℕ) (hb : ∀i,0<b i) (E : (Σ i : Fin r, Fin (b i)) ≃ Fin n) :
    Parseval (repeatedRows U b E) := by
  ext i j
  have H := congrArg (fun M : RMat d d => M i j) hU
  change (Uᵀ*U) i j=(1 : RMat d d) i j at H
  rw [←H]
  simp only [Matrix.mul_apply,transpose_apply]
  rw [←E.sum_comp (fun q => repeatedRows U b E q i * repeatedRows U b E q j),Fintype.sum_sigma]
  apply sum_congr rfl
  intro k _
  have hk : 0<(b k:ℝ) := by exact_mod_cast hb k
  simp only [repeatedRows,Equiv.symm_apply_apply,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    div_mul_div_comm,Real.mul_self_sqrt hk.le]
  field_simp

/-- Every entry of the weighted atom covariance of a replicated core is
explicit, even when the row groups have different finite multiplicities. -/
theorem repeated_covariance_entry {r d n : ℕ} (U : RMat r d) (b : Fin r → ℕ)
    (E : (Σ i : Fin r, Fin (b i)) ≃ Fin n) (a : Fin d → ℝ)
    (i j : Fin r) (u : Fin (b i)) (v : Fin (b j)) :
    let W := repeatedRows U b E
    (W*diagonal a*Wᵀ) (E ⟨i,u⟩) (E ⟨j,v⟩) =
      (U*diagonal a*Uᵀ) i j/(Real.sqrt (b i)*Real.sqrt (b j)) := by
  dsimp only
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,transpose_apply,repeatedRows,Equiv.symm_apply_apply,sum_div]
  exact sum_congr rfl (fun k _ => by ring)

end VolumePaper.PairEnd

