import VolumePaper.MultiEndOrder

namespace VolumePaper.MultiEnd
open Matrix Finset
open scoped BigOperators

theorem quadratic_form_reciprocal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (z : ι→ℝ) (nz : z≠0) :
    (z ⬝ᵥ z)^2≤(z ⬝ᵥ (A*ᵥz))*(z ⬝ᵥ (A⁻¹*ᵥz)) := by
  let b := z ⬝ᵥ (A*ᵥz)
  let d := z ⬝ᵥ z
  let u := A⁻¹*ᵥz
  let t := d/b
  have bp : 0<b := by simpa only [b,star_trivial] using hA.dotProduct_mulVec_pos nz
  have univ := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have au : A*ᵥu=z := by
    dsimp only [u]
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv A univ,one_mulVec]
  have ua : u ⬝ᵥ (A*ᵥz)=d := by
    rw [dotProduct_mulVec,←mulVec_transpose,show Aᵀ=A from hA.isHermitian,au]
  have H := hA.posSemidef.dotProduct_mulVec_nonneg (u-t • z)
  simp only [star_trivial,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,au,ua] at H
  rw [dotProduct_comm u z] at H
  change 0≤(z ⬝ᵥ u)-t*d-t*(d-t*b) at H
  have tb : t*b=d := div_mul_cancel₀ _ bp.ne'
  rw [tb,sub_self,mul_zero,sub_zero] at H
  have step := mul_nonneg bp.le H
  rw [mul_sub,←mul_assoc,mul_comm b t,tb] at step
  change d^2≤b*(z ⬝ᵥ u)
  nlinarith only [step]

private theorem pair_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (i j : ι) :
    let z : ι→ℝ := Pi.single i (1:ℝ)-Pi.single j 1
    z ⬝ᵥ (P*ᵥz)=P i i+P j j-P i j-P j i := by
  dsimp only
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub]
  simp only [single_dotProduct,mulVec_single,MulOpposite.op_one,one_smul,Matrix.col_apply]
  ring

/-- Two observations with the same signal row leave at least one
inverse quadratic cost at the scale of the weak diagonal variance. -/
theorem repeated_pair_inverse_cost {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A G B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosSemidef) (sum : A=G+B)
    {D : ℝ} (dp : 0<D) (diag : ∀ i,B i i≤D)
    (i j : ι) (ne : i≠j) (same : ∀ k,G i k=G j k) :
    1≤D*(A⁻¹ i i+A⁻¹ j j-A⁻¹ i j-A⁻¹ j i) := by
  let z : ι→ℝ := Pi.single i (1:ℝ)-Pi.single j 1
  have nz : z≠0 := by
    intro h
    have e := congrFun h i
    simpa [z,Pi.single_apply,ne] using e
  have z2 : z ⬝ᵥ z=2 := by
    have p := pair_form (1 : Matrix ι ι ℝ) i j
    norm_num [z,Matrix.one_apply,ne,Ne.symm ne] at p ⊢
  have g : z ⬝ᵥ (G*ᵥz)=0 := by
    rw [pair_form, same i,same j]
    ring
  have cross : 0≤B i i+B j j+B i j+B j i := by
    have H := hB.dotProduct_mulVec_nonneg (Pi.single i (1:ℝ)+Pi.single j 1)
    simp only [star_trivial,mulVec_add,add_dotProduct,dotProduct_add,single_dotProduct,
      mulVec_single,MulOpposite.op_one,one_smul,Matrix.col_apply] at H
    linarith only [H]
  have up : z ⬝ᵥ (A*ᵥz)≤4*D := by
    rw [sum,add_mulVec,dotProduct_add,g,zero_add,pair_form]
    linarith only [cross,diag i,diag j]
  have P : 0≤z ⬝ᵥ (A⁻¹*ᵥz) := by
    simpa only [star_trivial] using hA.inv.posSemidef.dotProduct_mulVec_nonneg z
  have Q := (quadratic_form_reciprocal A hA z nz).trans (mul_le_mul_of_nonneg_right up P)
  rw [z2,pair_form] at Q
  linarith only [Q]

theorem pairwise_trace_fibre {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (ps : P.PosSemidef) (F : Finset ι) (non : F.Nonempty)
    {D : ℝ} (Dp : 0≤D)
    (pair : ∀i∈F,∀j∈F,i≠j → 1≤D*(P i i+P j j-P i j-P j i)) :
    (F.card:ℝ)-1≤2*D*(∑i∈F,P i i) := by
  let N : ℝ := F.card
  let w : ι→ℝ := fun i => if i∈F then 1 else 0
  have np : 0<N := Nat.cast_pos.mpr non.card_pos
  have steps : (∑i∈F,∑j∈F,if i=j then (0:ℝ) else 1)≤
      ∑i∈F,∑j∈F,D*(P i i+P j j-P i j-P j i) := by
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    by_cases eq : i=j
    · subst j; simp only [if_true]; ring_nf; exact le_rfl
    · rw [if_neg eq]; exact pair i hi j hj eq
  have each (i : ι) (hi : i∈F) : (∑j∈F,if i=j then (0:ℝ) else 1)=N-1 := by
    rw [←sum_erase_add F _ hi]
    simp only [if_true,add_zero]
    have e : (∑j∈F.erase i,if i=j then (0:ℝ) else 1)=(∑j∈F.erase i,(1:ℝ)) := by
      apply sum_congr rfl
      intro j h
      exact if_neg (Ne.symm (mem_erase.mp h).1)
    rw [e,sum_const,nsmul_eq_mul,mul_one,card_erase_of_mem hi,Nat.cast_sub non.card_pos, Nat.cast_one]
  have lhs : (∑i∈F,∑j∈F,if i=j then (0:ℝ) else 1)=N*(N-1) := by
    rw [show (∑i∈F,∑j∈F,if i=j then (0:ℝ) else 1)=(∑i∈F,(N-1)) from sum_congr rfl each,
      sum_const,nsmul_eq_mul]
  have qr : 0≤∑i∈F,∑j∈F,P i j := by
    have pos := ps.dotProduct_mulVec_nonneg w
    simp only [star_trivial,dotProduct,Matrix.mulVec,w,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,
      sum_ite_mem,univ_inter] at pos
    exact pos
  have rhs : (∑i∈F,∑j∈F,D*(P i i+P j j-P i j-P j i))=
      D*(2*N*(∑i∈F,P i i)-2*(∑i∈F,∑j∈F,P i j)) := by
    simp only [←mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
    rw [sum_comm (s:=F) (t:=F) (f:=fun i j=>P j i)]
    ring
  rw [lhs,rhs] at steps
  apply le_of_mul_le_mul_left _ np
  nlinarith only [steps,mul_nonneg Dp qr]

/-- The duplicate deficit costs inverse trace even when the weak
covariance is correlated and only its diagonal is bounded. -/
theorem duplicate_covariance_debit {ι ν : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ν]
    (f : ι→ν) (A G B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosSemidef)
    (sum : A=G+B) {D : ℝ} (dp : 0<D) (diag : ∀i,B i i≤D)
    (rows : ∀i j,f i=f j → ∀ k,G i k=G j k) :
    (Fintype.card ι:ℝ)-((univ : Finset ι).image f).card≤2*D*A⁻¹.trace := by
  let J := (univ : Finset ι).image f
  let F (a : ν) := (univ : Finset ι).filter (fun i=>f i=a)
  have hit (a : ν) (ha : a∈J) : (F a).Nonempty := by
    obtain ⟨i,hi,eq⟩ := mem_image.mp ha
    exact ⟨i,mem_filter.mpr ⟨hi,eq⟩⟩
  have each (a : ν) (ha : a∈J) :
      ((F a).card:ℝ)-1≤2*D*(∑i∈F a,A⁻¹ i i) := by
    apply pairwise_trace_fibre A⁻¹ hA.inv.posSemidef (F a) (hit a ha) dp.le
    intro i hi j hj ne
    exact repeated_pair_inverse_cost A G B hA hB sum dp diag i j ne
      (rows i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  have H := sum_le_sum each
  have counts : (∑a∈J,((F a).card:ℝ))=Fintype.card ι := by
    simpa only [F,sum_const,nsmul_eq_mul,mul_one,card_univ] using
      (sum_fiberwise_of_maps_to (s:=(univ : Finset ι)) (t:=J)
      (fun j _=>mem_image_of_mem f (mem_univ j)) (fun _=>(1:ℝ)))
  have trace : (∑a∈J,∑i∈F a,A⁻¹ i i)=A⁻¹.trace :=
    sum_fiberwise_of_maps_to (fun j _=>mem_image_of_mem f (mem_univ j)) _
  rwa [sum_sub_distrib,counts,sum_const,nsmul_eq_mul,mul_one,←mul_sum,trace] at H

#print axioms repeated_pair_inverse_cost
#print axioms duplicate_covariance_debit
end VolumePaper.MultiEnd
