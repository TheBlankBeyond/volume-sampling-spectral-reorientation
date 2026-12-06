import VolumePaper.MultiEndDeficient
import VolumePaper.MultiEndErrors

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- Unseen head directions give the full active-head prior floor even after
other independent modes and arbitrary other physical measurements are
included. The conclusion bounds exactly the sum of the corresponding head
estimation errors. -/
theorem physical_hidden_block {n c t : ℕ} (v : Fin n → ℝ) (hv : ∀ j,0<v j)
    (O : Square n) (I : Finset (Fin n)) (C : Matrix (Fin n) I ℝ)
    (head : Fin t ↪ Fin n) (obs : Fin c ↪ I) (X : RMat c t)
    {L : ℝ} (hL : 0<L) (prior : ∀ j,L≤v (head j))
    (sig : ∀ i j,O (obs i) (head j)=X i j)
    (outside : ∀ x : I,x ∉ Set.range obs → ∀ j,O x (head j)=0)
    (hidden : ∃ w : Fin t → ℝ,w≠0 ∧ X*ᵥw=0) :
    L ≤ ∑ j : Fin t, ∑ k,v k*((if head j=k then 1 else 0)-
      ∑ x : I,C (head j) x*O x k)^2 := by
  classical
  let B : RMat t c := fun j i => C (head j) (obs i)
  let T := (1 : Square t)-B*X
  let cost (j : Fin t) (k : Fin n) := v k*((if head j=k then 1 else 0)-
    ∑ x : I,C (head j) x*O x k)^2
  have same (j k : Fin t) : cost j (head k)=v (head k)*(T j k)^2 := by
    have off (x : I) (_ : x ∈ univ) (hx : x ∉ univ.map obs) :
        C (head j) x * O x (head k)=0 := by
      have hr : x ∉ Set.range obs := by rintro ⟨i,rfl⟩; exact hx (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
      rw [outside x hr k,mul_zero]
    have e := sum_subset (subset_univ (univ.map obs)) off
    simp only [sum_map,sig] at e
    simp only [cost,head.injective.eq_iff,←e]
    rfl
  have per (j : Fin t) : L*(T*Tᵀ) j j ≤ ∑ k,cost j k := by
    have part := sum_le_sum_of_subset_of_nonneg (f:=cost j) (subset_univ (univ.map head))
      (fun k _ _ => mul_nonneg (hv k).le (sq_nonneg _))
    rw [sum_map] at part
    simp_rw [same] at part
    apply le_trans _ part
    have bound := sum_le_sum (s:=univ) (fun k _ =>
      mul_le_mul_of_nonneg_right (prior k) (sq_nonneg (T j k)))
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum,pow_two] using bound
  have total := sum_le_sum (s:=univ) (fun j _ => per j)
  rw [←mul_sum] at total
  have loss := unseen_signal_loss X B hidden
  change 1 ≤ (T*Tᵀ).trace at loss
  exact (show L ≤ L*(T*Tᵀ).trace by simpa using mul_le_mul_of_nonneg_left loss hL.le).trans total

#print axioms physical_hidden_block
end VolumePaper.MultiEnd
