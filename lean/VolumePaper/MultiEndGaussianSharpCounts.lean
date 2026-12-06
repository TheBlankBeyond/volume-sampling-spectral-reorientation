import VolumePaper.MultiEndGaussianSimultaneous

namespace VolumePaper.MultiEnd
open Finset Real MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- When all tested column sets have size at most t, choose their union
and then a subset of the union. This charges the smaller binary entropy
instead of ternary entropy on every physical label. -/
theorem gaussian_first_test_count (N t h : ℕ) : Fintype.card (GaussianDistanceTest N t h) ≤ 2^N*2^t := by
  classical
  let B := {s : Finset (Fin N) // s.card≤t}
  let S (p : GaussianDistanceTest N t h) : B :=
    ⟨p.val.1∪p.val.2,by rw [card_union_of_disjoint p.property.1,p.property.2.1]; exact p.property.2.2⟩
  let pack (p : GaussianDistanceTest N t h) : Σs : B,Finset s.val :=
    ⟨S p,univ.filter (fun i => i.val∈p.val.2)⟩
  let undo (y : Σs : B,Finset s.val) := let C := y.2.map (Function.Embedding.subtype _); (y.1.val \ C,C)
  have read (p : GaussianDistanceTest N t h) : undo (pack p)=p.val := by
    have eq : (pack p).2.map (Function.Embedding.subtype _)=p.val.2 := by
      ext a
      change a∈(univ.filter (fun i : (S p).val => i.val∈p.val.2)).map _ ↔ a∈p.val.2
      simp only [mem_map,mem_filter,mem_univ,true_and,Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨b,k,rfl⟩
        exact k
      · intro ha
        exact ⟨⟨a,mem_union_right _ ha⟩,ha,rfl⟩
    dsimp only [undo]
    rw [eq]
    refine Prod.ext ?_ (by rfl)
    ext a
    change a∈(p.val.1∪p.val.2)\p.val.2 ↔ a∈p.val.1
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,disjoint_left.mp p.property.1 h⟩⟩
  have inj : Function.Injective pack := fun p q h => Subtype.ext ((read p).symm.trans ((congrArg undo h).trans (read q)))
  apply (Fintype.card_le_of_injective _ inj).trans
  rw [Fintype.card_sigma]
  have each (s : B) : Fintype.card (Finset s.val)≤2^t := by
    simp only [Fintype.card_finset,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by decide) s.property
  have bound := sum_le_sum (s:=univ) (fun i _ => each i)
  rw [sum_const,card_univ,nsmul_eq_mul] at bound
  apply bound.trans (Nat.mul_le_mul_right _ ?_)
  have cap := Fintype.card_le_of_injective (fun a : B => a.val) Subtype.val_injective
  simpa only [Fintype.card_finset,Fintype.card_fin] using cap

theorem gaussian_first_entropy : 2<9*((7:ℝ)/2-1-log (7/2))/2-5*log 2 := by
  have l2 := Real.log_div_le_sum_range_add (x:=1/3) (by norm_num) (by norm_num) 6
  have l7 := Real.log_div_le_sum_range_add (x:=5/9) (by norm_num) (by norm_num) 9
  norm_num [sum_range_succ] at l2 l7
  linarith

theorem chi_joint_rates : exp (-1)<1-exp (-(1:ℝ)/2) ∧ exp (-(1:ℝ)/4)<1-exp (-2) := by
  have lo : 13/8≤exp ((1:ℝ)/2) := by
    have := Real.quadratic_le_exp_of_nonneg (by norm_num : 0≤(1:ℝ)/2)
    linarith
  have half : exp (-(1:ℝ)/2)≤8/13 := by
    rw [neg_div,Real.exp_neg,←one_div,show (8/13:ℝ)=1/(13/8) by norm_num]
    exact one_div_le_one_div_of_le (by norm_num) lo
  have one : exp (-1)≤(8/13:ℝ)^2 := by
    rw [show (-1:ℝ)=((2:ℕ):ℝ)*(-1/2) by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le half 2
  have two : exp (-2)≤1/5 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ)≤2)])
  have small : exp (-(1:ℝ)/4)<4/5 := by
    rw [neg_div,Real.exp_neg,←one_div,show (4/5:ℝ)=1/(5/4) by norm_num]
    apply one_div_lt_one_div_of_lt (by norm_num)
    linarith only [Real.add_one_lt_exp (by norm_num : (1:ℝ)/4 ≠ 0)]
  exact ⟨by linarith,by linarith⟩

#print axioms gaussian_first_test_count
#print axioms chi_joint_rates
end VolumePaper.MultiEnd
