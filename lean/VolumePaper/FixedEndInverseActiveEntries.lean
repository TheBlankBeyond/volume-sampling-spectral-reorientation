import VolumePaper.FixedEndPileOrbit
import VolumePaper.FixedEndSpectralRows
import VolumePaper.FixedEndInverseWalshFrame

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

/-- Exact entry decomposition of the active inverse orbit. The skeleton acts
on bin means; the contrast covariance is supported separately in each bin. -/
theorem inverse_active_entries {h d n : ℕ}
    (e : (Σ _i : Fin h,Fin (d+1)) ≃ Fin n) (f : (Fin h ⊕ (Σ _i : Fin h,Fin d)) ≃ Fin n)
    (O : Square n) (W : Square h) (P : Fin h → Square (d+1)) (c : ℝ)
    (means : ∀ i a j,O (e ⟨i,a⟩) (f (.inl j))=c*W i j)
    (localRows : ∀ i a j,O (e ⟨i,a⟩) (f (.inr ⟨i,j⟩))=P i a j.succ)
    (cross : ∀ i j,i≠j → ∀ a l,O (e ⟨i,a⟩) (f (.inr ⟨j,l⟩))=0)
    (v : Fin n → ℝ) (i j : Fin h) (a b : Fin (d+1)) :
    orientation v O (e ⟨i,a⟩) (e ⟨j,b⟩)=
      c^2*orientation (fun k => v (f (.inl k))) W i j+
        if i=j then orientation (Fin.cons 0 (fun k : Fin d => v (f (.inr ⟨i,k⟩)))) (P i) a b else 0 := by
  rw [pairtail_orient_entry,←Equiv.sum_comp f,Fintype.sum_sum_type,Fintype.sum_sigma]
  congr 1
  · rw [pairtail_orient_entry,Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    rw [means,means]
    ring
  · rw [Finset.sum_eq_single i]
    · by_cases same : i=j
      · subst j
        rw [if_pos rfl,pairtail_orient_entry,Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ,mul_zero,zero_mul,zero_add,localRows]
      · rw [if_neg same]
        simp [cross j i (Ne.symm same)]
    · intro k _ neq
      simp [cross i k (Ne.symm neq)]
    · simp

/-- A prescribed bounded nonnegative spectrum gives a pointwise absolute
entry bound after an arbitrary real orthogonal rotation. -/
theorem inverse_coarse_entry_bound {h : ℕ} (w : Fin h → ℝ) (w0 : ∀ k,0≤w k)
    (A : ℝ) (hA : 0≤A) (cap : ∀ k,w k≤A) (W : Square h) (ho : Orthogonal W)
    (i j : Fin h) : |orientation w W i j|≤A := by
  have rows (s : Fin h) : ∑ k,(W s k)^2=1 := by
    have eq : W*Wᵀ=1 := Matrix.mul_eq_one_comm.mp ho
    have h := congrArg (fun M : Square _ => M s s) eq
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,←pow_two] using h
  have xy : (∑ k,|W i k| * |W j k|)≤1 := by
    have sq := sum_mul_sq_le_sq_mul_sq univ (fun k => |W i k|) (fun k => |W j k|)
    simp only [sq_abs,rows,one_mul] at sq
    exact (sq_le_sq₀ (sum_nonneg (fun k _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))) zero_le_one).mp
      (by simpa using sq)
  rw [pairtail_orient_entry]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    ∑ k,|W i k*w k*W j k| ≤ ∑ k,A*(|W i k| * |W j k|) := by
      apply sum_le_sum
      intro k _
      rw [abs_mul,abs_mul,abs_of_nonneg (w0 k),mul_right_comm, mul_comm (|W i k| * |W j k|)]
      exact mul_le_mul_of_nonneg_right (cap k) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ A := by rw [←Finset.mul_sum]; simpa using mul_le_mul_of_nonneg_left xy hA

end
end VolumePaper.FixedEnd

