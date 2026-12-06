import VolumePaper.FixedEndInverseRidge
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace VolumePaper.FixedEnd
open Finset
open scoped BigOperators Classical
noncomputable section

/-- A nontrivial real sign character of a finite additive group sums to zero. -/
theorem sign_character_sum {F : Type*} [AddCommGroup F] [Fintype F]
    (χ : F → ℝ) (hadd : ∀ x y,χ (x+y)=χ x*χ y) (hn : ∃ x,χ x≠1) :
    ∑ x,χ x=0 := by
  obtain ⟨x,hx⟩ := hn
  have eq := Equiv.sum_comp (Equiv.addLeft x) χ
  change ∑ y,χ (x+y)=∑ y,χ y at eq
  simp_rw [hadd,←mul_sum] at eq
  exact (mul_eq_zero.mp (show (χ x-1)*(∑ y,χ y)=0 by linarith only [eq])).resolve_left (sub_ne_zero.mpr hx)

/-- For a finite field, a family of distinct nonzero scalar multipliers produces
a simultaneous prefix discrepancy bound. Columns are indexed by u then t,
using (t,α_t u). An arbitrary set of complete u-blocks has sign sum at
most |F|√|T| and a partial block costs at most |T|. -/
theorem field_block_discrepancy {F T : Type*} [Field F] [Fintype F] [Fintype T]
    (α : T ↪ F) (ha : ∀ t,α t≠0) (χ : F → ℝ)
    (hadd : ∀ x y,χ (x+y)=χ x*χ y) (hsgn : ∀ x,(χ x)^2=1) (hnt : ∃ x,χ x≠1)
    (b : T → ℝ) (hb : ∀ t,(b t)^2=1) :
    (Function.Bijective (fun z : F × T => (z.2,α z.2*z.1))) ∧
    ∀ (A : Finset F) (u : F) (P : Finset T),
      |(∑ x∈A,∑ t,b t*χ (α t*x))+(∑ t∈P,b t*χ (α t*u))| ≤
        (Fintype.card F:ℝ)*Real.sqrt (Fintype.card T)+(Fintype.card T:ℝ) := by
  refine ⟨?_,?_⟩
  · constructor
    · rintro ⟨x,t⟩ ⟨y,v⟩ h
      obtain ⟨rfl,e⟩ := Prod.mk.inj h
      have xy := mul_left_cancel₀ (ha t) e
      cases xy
      rfl
    · rintro ⟨t,x⟩
      exact ⟨(x/α t,t),by simp [mul_comm (α t),div_mul_cancel₀ _ (ha t)]⟩
  have hzero : χ 0=1 := by
    have h := hadd 0 0
    simp only [add_zero] at h
    nlinarith only [h,hsgn 0]
  have hneg (x) : χ (-x)=χ x := by
    have h := hadd (-x) x
    rw [neg_add_cancel,hzero] at h
    have q : χ x≠0 := by intro e; simpa [e] using hsgn x
    apply mul_right_cancel₀ q
    nlinarith only [h,hsgn x]
  have ortho (t v : T) : (∑ x,χ (α t*x)*χ (α v*x))=
      if t=v then (Fintype.card F:ℝ) else 0 := by
    split_ifs with h
    · subst v
      simp [←sq,hsgn]
    · have eq (x : F) : χ (α t*x)*χ (α v*x)=χ ((α t-α v)*x) := by
        rw [sub_mul,sub_eq_add_neg,hadd,hneg]
      simp_rw [eq]
      exact (Equiv.sum_comp (Equiv.mulLeft₀ (α t-α v) (sub_ne_zero.mpr (α.injective.ne h))) χ).trans
        (sign_character_sum χ hadd hnt)
  let B (u : F) := ∑ t,b t*χ (α t*u)
  have energy : (∑ u,(B u)^2)=(Fintype.card F:ℝ)*(Fintype.card T:ℝ) := by
    simp only [B,pow_two,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
    conv_lhs => congr; rfl; ext t; rw [sum_comm]
    have term t v : (∑ x,(b t*χ (α t*x))*(b v*χ (α v*x))) =
        b t*b v*(if t=v then (Fintype.card F:ℝ) else 0) := by
      rw [←ortho,Finset.mul_sum]
      exact sum_congr rfl (fun x _ => by ring)
    simp_rw [term]
    simp [mul_ite,←sq,hb,mul_comm]
  intro A u P
  have cs : (∑ u∈A,B u)^2≤(A.card:ℝ)*∑ u∈A,(B u)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) B
  have sub : (∑ x∈A,(B x)^2)≤∑ x,(B x)^2 := sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  have cap : (A.card:ℝ)≤Fintype.card F := by exact_mod_cast A.card_le_univ
  have sums := cs.trans (mul_le_mul cap (sub.trans energy.le) (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
  have absB : |∑ x∈A,B x|≤(Fintype.card F:ℝ)*Real.sqrt (Fintype.card T) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    convert sums using 1 <;> ring
  have one (t : T) : |b t*χ (α t*u)|=1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs,mul_pow,hb,hsgn,one_pow,one_mul]
  have part : |∑ t∈P,b t*χ (α t*u)|≤(Fintype.card T:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa [one] using (show (P.card:ℝ)≤Fintype.card T by exact_mod_cast P.card_le_univ)
  exact (abs_add_le _ _).trans (add_le_add absB part)

end
end VolumePaper.FixedEnd

