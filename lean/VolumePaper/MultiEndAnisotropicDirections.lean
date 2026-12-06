import VolumePaper.MultiEndGaussianMatrixSplit

namespace VolumePaper.MultiEnd
open Finset
open scoped BigOperators

/-- A low trace pairing forces a specified-sized set of individually bad
directions whenever the first matrix has enough effective rank. -/
theorem low_weighted_sum_directions {N L : ℕ} (a x : Fin N→ℝ) {M h H : ℝ}
    (an : ∀i,0≤a i) (xn : ∀i,0≤x i) (cap : ∀i,a i≤M) (mp : 0<M) (hp : 0<H)
    (rank : H*((L:ℝ)*M)≤(H-h)*(∑i,a i)) (low : (∑i,a i*x i)≤h*(∑i,a i)) :
    ∃J : Finset (Fin N),J.card=L ∧ ∀i∈J,x i≤H := by
  classical
  let I := univ.filter (fun i=>x i≤H)
  have small : (∑i∈I,a i)≤I.card*M := by
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=I) (fun i _=>cap i)
  have large : H*(∑i∈Iᶜ,a i)≤∑i∈Iᶜ,a i*x i := by
    rw [mul_sum]
    apply sum_le_sum; intro i hi
    have bad : ¬x i≤H := by simpa [I] using hi
    simpa only [mul_comm H] using mul_le_mul_of_nonneg_left (not_le.mp bad).le (an i)
  have incl := sum_le_sum_of_subset_of_nonneg (f:=fun i=>a i*x i) (subset_univ Iᶜ)
    (fun i _ _=>mul_nonneg (an i) (xn i))
  have mass := sum_add_sum_compl I a
  have sz : L≤I.card := by
    by_contra! less
    have strict := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr less : (I.card:ℝ)<L) mp) hp
    have split := congrArg (fun t : ℝ=>H*t) mass
    linarith only [strict,rank,large.trans (incl.trans low),mul_le_mul_of_nonneg_left small hp.le,split]
  obtain ⟨J,sub,count⟩ := exists_subset_card_eq sz
  exact ⟨J,count,fun i hi=>(mem_filter.mp (sub hi)).2⟩

#print axioms low_weighted_sum_directions
end VolumePaper.MultiEnd
