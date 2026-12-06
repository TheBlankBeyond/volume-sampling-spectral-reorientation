import VolumePaper.FixedEndTuples

namespace VolumePaper.FixedEnd
open Finset
open scoped BigOperators
noncomputable section

private theorem two_draw_marginal {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (p : β → ℝ) (hm : ∑ i, p i=1) {i j : α} (hij : i≠j) (a b : β) :
    (∑ f : α → β, (∏ l, p (f l)) *
      ((if f i=a then 1 else 0)*(if f j=b then 1 else 0))) = p a*p b := by
  let w (l : α) (x : β) := p x *
    ((if l=i then (if x=a then 1 else 0) else 1)*
     (if l=j then (if x=b then 1 else 0) else 1))
  have hprod (f : α → β) : (∏ l, w l (f l)) =
      (∏ l, p (f l))*((if f i=a then 1 else 0)*(if f j=b then 1 else 0)) := by
    simp only [w,prod_mul_distrib]
    simp
  have hsum (l : α) : (∑ x, w l x) =
      ((if l=i then p a else 1)*(if l=j then p b else 1)) := by
    by_cases hli : l=i
    · subst l; simp [w,hij,mul_ite]
    by_cases hlj : l=j
    · subst l; simp [w,hli,mul_ite]
    simp [w,hli,hlj,hm]
  simp_rw [← hprod,← Fintype.prod_sum,hsum,prod_mul_distrib]
  simp

theorem independent_pair_expectation {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (p : β → ℝ) (hm : ∑ i, p i=1) {i j : α} (hij : i≠j) (g : β → β → ℝ) :
    (∑ f : α → β, (∏ l, p (f l))*g (f i) (f j)) = ∑ a, ∑ b, p a*p b*g a b := by
  classical
  have expand (f : α → β) : g (f i) (f j) =
      ∑ a, ∑ b, g a b*((if f i=a then 1 else 0)*(if f j=b then 1 else 0)) := by
    simp [mul_ite,eq_comm]
  calc
    _ = ∑ f : α → β, ∑ a, ∑ b, g a b*((∏ l, p (f l))*
        ((if f i=a then 1 else 0)*(if f j=b then 1 else 0))) := by
      apply sum_congr rfl
      intro f _
      rw [expand]
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      ring
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [← mul_sum,two_draw_marginal p hm hij]
      ring

/-- If a prescribed good event has enough probability then it contains a
word all of whose distinct positions have small pair cost. The two positions
may evaluate to the same physical label. The event can be any finite set of
words; no independence of the event and the noise is used. -/
theorem select_word_in_event {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (p : β → ℝ) (hp : ∀ b, 0 ≤ p b) (hm : ∑ b, p b=1)
    (g : β → β → ℝ) (hg : ∀ a b, 0 ≤ g a b)
    (E : Finset (α → β)) (P : Finset (α × α)) (hP : ∀ z ∈ P, z.1≠z.2)
    (η : ℝ) (hE : (P.card:ℝ)*(∑ a, ∑ b, p a*p b*g a b) <
      (∑ f ∈ E, ∏ l, p (f l))*η) :
    ∃ f ∈ E, ∀ z ∈ P, g (f z.1) (f z.2) < η := by
  classical
  let q := fun f : α → β => ∏ l, p (f l)
  let h := fun f : α → β => ∑ z ∈ P, g (f z.1) (f z.2)
  have hq (f) : 0 ≤ q f := prod_nonneg (fun l _ => hp (f l))
  have hh (f) : 0 ≤ h f := sum_nonneg (fun z _ => hg _ _)
  have avg : ∑ f, q f*h f = (P.card:ℝ)*(∑ a, ∑ b, p a*p b*g a b) := by
    simp_rw [h,mul_sum]
    rw [sum_comm]
    calc
      _ = ∑ _z ∈ P, (∑ a, ∑ b, p a*p b*g a b) := sum_congr rfl
        (fun z hz => independent_pair_expectation p hm (hP z hz) g)
      _ = _ := by simp [nsmul_eq_mul, mul_sum]
  by_contra! hbad
  have major (f) (hf : f∈E) : η ≤ h f := by
    obtain ⟨z,hz,hl⟩ := hbad f hf
    exact hl.trans (single_le_sum (fun z _ => hg (f z.1) (f z.2)) hz)
  have lower := sum_le_sum (s := E) (fun f hf => mul_le_mul_of_nonneg_left (major f hf) (hq f))
  have upper : ∑ f ∈ E, q f*h f ≤ ∑ f, q f*h f :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun f _ _ => mul_nonneg (hq f) (hh f))
  rw [← sum_mul] at lower
  rw [avg] at upper
  exact (not_lt_of_ge (lower.trans upper)) hE

end
end VolumePaper.FixedEnd
