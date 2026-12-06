import VolumePaper.FixedEndInverseWalshBounds

namespace VolumePaper.FixedEnd
open Finset
open scoped BigOperators Classical
noncomputable section

def blockRank {U T : Type*} [Fintype U] [Fintype T] :
    U × T ≃ Fin (Fintype.card U*Fintype.card T) :=
  ((Fintype.equivFin U).prodCongr (Fintype.equivFin T)).trans finProdFinEquiv

theorem block_prefix_sum {U T : Type*} [Fintype U] [Fintype T]
    (p : U → T → ℝ) (u : U) (t : T) :
    (∑ z : U × T,if blockRank z<blockRank (u,t) then p z.1 z.2 else 0) =
      (∑ x∈univ.filter (fun x => Fintype.equivFin U x<Fintype.equivFin U u),∑ y,p x y)+
      (∑ y∈univ.filter (fun y => Fintype.equivFin T y<Fintype.equivFin T t),p u y) := by
  let E := Fintype.equivFin U
  let R := Fintype.equivFin T
  have lex (x : U) (y : T) : blockRank (x,y)<blockRank (u,t) ↔ E x<E u ∨ (x=u ∧ R y<R t) := by
    change (R y).val+Fintype.card T*(E x).val < (R t).val+Fintype.card T*(E u).val ↔ _
    have yb := (R y).isLt
    have tb := (R t).isLt
    by_cases xl : E x<E u
    · have hh := Nat.mul_le_mul_left (Fintype.card T) (Nat.succ_le_of_lt xl)
      rw [Nat.mul_succ] at hh
      exact iff_of_true (by omega) (Or.inl xl)
    · by_cases eq : x=u
      · subst u
        simp only [lt_self_iff_false, true_and, false_or, Nat.add_lt_add_iff_right]
        rfl
      · have gt : (E u).val<(E x).val := lt_of_le_of_ne (le_of_not_gt xl) (Ne.symm (Fin.val_injective.ne (E.injective.ne eq)))
        have hh := Nat.mul_le_mul_left (Fintype.card T) (Nat.succ_le_of_lt gt)
        rw [Nat.mul_succ] at hh
        exact iff_of_false (by omega) (by simp [xl,eq])
  rw [Fintype.sum_prod_type]
  simp_rw [lex]
  rw [sum_filter,sum_filter]
  rw [←show (∑ x : U, if x=u then ∑ y : T, if R y<R t then p u y else 0 else 0)=
    ∑ y : T,if R y<R t then p u y else 0 by simp]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : E x<E u
  · have ne : x≠u := by rintro rfl; exact lt_irrefl _ h
    simp [h,ne,E]
  · by_cases eq : x=u
    · subst x
      simp [E,R]
    · simp [h,eq,E]

end
end VolumePaper.FixedEnd

