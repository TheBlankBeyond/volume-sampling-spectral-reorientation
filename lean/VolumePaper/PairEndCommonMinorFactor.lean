import VolumePaper.PairEndIntegralTemplate

namespace VolumePaper.PairEnd
open Finset Matrix VolumePaper.Model
open scoped BigOperators

/-- If every nonzero minor has a common column, its spectral weight cancels
in the residual quotient. Positivity of the actual spectrum is enough even
when the rational lower corner vanishes in that column. -/
theorem common_minor_column_cancel {n : ℕ} (O : Matrix (Fin n) (Fin n) ℝ)
    (i j p : Fin n) (w : Fin n→ℝ) {t : ℝ} (tp : 0<t)
    (support : ∀ a b, a≠p → b≠p → pairWeight (O i) (O j) a b=0)
    (hden : 0 < ∑a,∑b,(Function.update w p 1 a)*(Function.update w p 1 b)*
      pairWeight (O i) (O j) a b) :
    (0 < ∑a,∑b,(Function.update w p t a)*(Function.update w p t b)*
      pairWeight (O i) (O j) a b) ∧
    pairQuotient O i j (Function.update w p t)=
      pairQuotient O i j (Function.update w p 1) := by
  classical
  let v := Function.update w p t
  let u := Function.update w p 1
  let W := pairWeight (O i) (O j)
  have e (a b) : v a*v b*W a b=t*(u a*u b*W a b) := by
    by_cases ha : a=p <;> by_cases hb : b=p
    · subst a b
      simp [v,u,W,pairWeight]
    · subst a
      simp [v,u,Function.update_of_ne hb,mul_assoc]
    · subst b
      simp [v,u,Function.update_of_ne ha]
      ring
    · simp [W,support a b ha hb]
  have sum : (∑a,v a)=t+(∑a,u a)-1 := by
    rw [←sum_erase_add _ _ (mem_univ p),←sum_erase_add (f:=u) _ (mem_univ p)]
    have rem : (∑a∈univ.erase p,v a)=∑a∈univ.erase p,u a := by
      apply sum_congr rfl
      intro a ha
      have ne := (mem_erase.mp ha).1
      simp [v,u,Function.update_of_ne ne]
    rw [rem]
    simp only [v,u,Function.update_self]
    ring
  have e' (a b) : v a*v b*W a b*((∑q,v q)-v a-v b)=
      t*(u a*u b*W a b*((∑q,u q)-u a-u b)) := by
    rw [e]
    by_cases ha : a=p <;> by_cases hb : b=p
    · subst a b
      simp [W,pairWeight]
    · subst a
      simp only [sum,v,u,Function.update_self,Function.update_of_ne hb]
      ring
    · subst b
      simp only [sum,v,u,Function.update_self,Function.update_of_ne ha]
      ring
    · simp [W,support a b ha hb]
  have den : (∑a,∑b,v a*v b*W a b)=t*(∑a,∑b,u a*u b*W a b) := by
    simp only [e,mul_sum]
  have num : (∑a,∑b,v a*v b*W a b*((∑q,v q)-v a-v b))=
      t*(∑a,∑b,u a*u b*W a b*((∑q,u q)-u a-u b)) := by
    simp only [e',mul_sum]
  change 0<(∑a,∑b,v a*v b*W a b) ∧ _
  refine ⟨den.symm ▸ mul_pos tp hden,?_⟩
  unfold pairQuotient
  change (∑a,∑b,v a*v b*W a b*((∑q,v q)-v a-v b))/(∑a,∑b,v a*v b*W a b)=_
  rw [num,den,mul_div_mul_left _ _ tp.ne']

#print axioms common_minor_column_cancel
end VolumePaper.PairEnd
