import VolumePaper.FixedEndInverseWalshPrefix

namespace VolumePaper.FixedEnd
open Finset
open scoped BigOperators Classical
noncomputable section

/-- One deterministic order works simultaneously for every nontrivial real
sign character of T×F. The cardinal restriction supplies distinct nonzero
slopes t↦α_t independently of the character. -/
theorem field_character_order {F T : Type*} [Field F] [Fintype F]
    [AddCommGroup T] [Fintype T] (α : T ↪ F) (ha : ∀ t,α t≠0) :
    ∃ E : T × F ≃ Fin (Fintype.card F*Fintype.card T),
      ∀ (χ : T × F → ℝ), (∀ x y,χ (x+y)=χ x*χ y) → (∀ x,(χ x)^2=1) →
      (∃ x,χ x≠1) → ∀ z,
        |∑ x : T × F,if E x<E z then χ x else 0|≤
          (Fintype.card F:ℝ)*Real.sqrt (Fintype.card T)+(Fintype.card T:ℝ) := by
  let D : F × T ≃ T × F :=
    { toFun := fun z => (z.2,α z.2*z.1)
      invFun := fun z => (z.2/α z.1,z.1)
      left_inv := by rintro ⟨u,t⟩; simp [ha]
      right_inv := by rintro ⟨t,u⟩; simp [mul_comm (α t),ha] }
  let E := D.symm.trans blockRank
  refine ⟨E,?_⟩
  intro χ hadd hsign hn z
  let χF (x : F) := χ (0,x)
  let b (t : T) := χ (t,0)
  have addF x y : χF (x+y)=χF x*χF y := by simpa [χF] using hadd (0,x) (0,y)
  have addT x y : b (x+y)=b x*b y := by simpa [b] using hadd (x,0) (y,0)
  have split t u : χ (t,u)=b t*χF u := by simpa [b,χF] using hadd (t,0) (0,u)
  have lift : (∑ x : T × F,if E x<E z then χ x else 0)=
      ∑ v : F × T,if blockRank v<blockRank (D.symm z) then b v.2*χF (α v.2*v.1) else 0 := by
    rw [←Equiv.sum_comp D (fun x => if E x<E z then χ x else 0)]
    apply sum_congr rfl
    rintro ⟨u,t⟩ _
    simp [E,D,split,ha]
  rw [lift,block_prefix_sum (fun u t => b t*χF (α t*u)) (D.symm z).1 (D.symm z).2]
  by_cases non : ∃ x,χF x≠1
  · exact (field_block_discrepancy α ha χF addF (fun x => hsign (0,x)) non b (fun t => hsign (t,0))).2 _ _ _
  · have triv (x) : χF x=1 := not_ne_iff.mp (fun h => non ⟨x,h⟩)
    have tb : ∃ t,b t≠1 := by
      obtain ⟨⟨t,u⟩,h⟩ := hn
      exact ⟨t,fun eq => h (by rw [split,eq,triv,mul_one])⟩
    simp only [triv,mul_one,sign_character_sum b addT tb,sum_const_zero,zero_add]
    let P := univ.filter (fun t : T => Fintype.equivFin T t<Fintype.equivFin T (D.symm z).2)
    have bound (t : T) : |b t|=1 := by
      apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
      rw [sq_abs,one_pow]
      exact hsign (t,0)
    apply (abs_sum_le_sum_abs _ _).trans
    simp only [bound,sum_const,nsmul_eq_mul,mul_one]
    apply le_add_of_nonneg_of_le (by positivity)
    exact_mod_cast P.card_le_univ

end
end VolumePaper.FixedEnd

