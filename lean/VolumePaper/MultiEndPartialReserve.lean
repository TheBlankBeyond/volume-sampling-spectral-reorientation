import VolumePaper.MultiEndDirectReserveGlobal

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Any observed reserve row displaces one active row, even if part of
the reserve is missing. -/
theorem partial_reserve_active_card {n p k : ℕ} (active I : Finset (Fin n))
    (F : Fin p ↪ Fin n) (outside : ∀j,F j∉active) (ic : I.card=k) :
    ((univ : Finset I).filter (fun x => x.val∈active)).card+p≤
      k+(univ.filter (fun i : Fin p => F i∉I)).card := by
  classical
  let R := univ.filter (fun i : Fin p => F i∉I)
  let S := Rᶜ
  let g : Fin S.card ↪ Fin p := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have present (i : Fin S.card) : F (g i)∈I := by
    have h := (S.equivFin.symm i).property
    simpa [S,R,g] using h
  have card := reserve_active_card active I (g.trans F) (fun i => outside _) ic present
  have parts : S.card+R.card=p := by simp [S,card_compl]; have := card_le_univ R; simp at this; omega
  change _≤k+R.card
  omega

/-- Every entirely unobserved isolated physical signal costs its full
diagonal weight for every linear estimator. Sum this cost over the
missing reserve labels. -/
theorem isolated_reserve_count_cost {n p : ℕ} (I : Finset (Fin n)) (O : Square n)
    (C : Matrix (Fin n) I ℝ) (w : Fin n → ℝ) (wp : ∀j,0<w j)
    (F H : Fin p ↪ Fin n) {L : ℝ} (strong : ∀i,L≤w (H i))
    (absent : ∀i,F i∉I → ∀x : I,O x.val (H i)=0) :
    L*((univ.filter (fun i : Fin p => F i∉I)).card:ℝ)≤
      ∑j,∑k,w k*((if j=k then 1 else 0)-∑x : I,C j x*O x k)^2 := by
  classical
  let R := univ.filter (fun i : Fin p => F i∉I)
  let err (j k : Fin n) := w k*((if j=k then 1 else 0)-∑x : I,C j x*O x k)^2
  have non (j k) : 0≤err j k := mul_nonneg (wp _).le (sq_nonneg _)
  change L*(R.card:ℝ)≤∑j,∑k,err j k
  calc L*(R.card:ℝ) = ∑i ∈ R,L := by simp [mul_comm]
       _ ≤ ∑i ∈ R,∑k,err (H i) k := by
         apply sum_le_sum
         intro i hi
         have zero := absent i (mem_filter.mp hi).2
         have eq : err (H i) (H i)=w (H i) := by simp [err,zero]
         exact (strong i).trans (eq.symm.le.trans (single_le_sum (fun k _ => non (H i) k) (mem_univ _)))
       _ = ∑j ∈ R.map H,∑k,err j k := by rw [sum_map]
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => sum_nonneg (fun k _ => non j k))

#print axioms partial_reserve_active_card
#print axioms isolated_reserve_count_cost
end VolumePaper.MultiEnd

