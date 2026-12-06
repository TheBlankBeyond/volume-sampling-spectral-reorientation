import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

namespace VolumePaper.FixedEnd
open MvPolynomial Finset
open scoped BigOperators

/-- The indeterminate e_j, extended by e_0=1 and e_j=0 beyond the
number of roots. Indices of variables are zero based. -/
noncomputable def integerElementaryVariable (n j : ℕ) : MvPolynomial (Fin n) ℤ :=
  if j=0 then 1 else if h : j-1<n then X ⟨j-1,h⟩ else 0

/-- An explicit coefficient-uniform Newton recursion. No choice of a
preimage under the symmetric polynomial homomorphism is involved. -/
noncomputable def integerPowerSum (n m : ℕ) : MvPolynomial (Fin n) ℤ :=
  if h : m=0 then (n:ℕ) else
    (-1)^(m+1)*(m:ℕ)*integerElementaryVariable n m -
      ∑ a ∈ ((antidiagonal m).filter (fun a => 0<a.1 ∧ a.1<m)).attach,
        (-1)^a.val.1*integerElementaryVariable n a.val.1*integerPowerSum n a.val.2
termination_by m
decreasing_by
  have ha := mem_filter.mp a.property
  have sum := mem_antidiagonal.mp ha.1
  omega

private theorem eval_integerElementaryVariable (n k : ℕ) :
    eval₂Hom C (fun i : Fin n => esymm (Fin n) ℤ (i.val+1)) (integerElementaryVariable n k)=
      esymm (Fin n) ℤ k := by
  by_cases h : k=0
  · subst k
    simp [integerElementaryVariable,esymm_zero]
  by_cases hkn : k-1<n
  · rw [integerElementaryVariable,if_neg h,dif_pos hkn,eval₂Hom_X']
    have z : k-1+1=k := by omega
    rw [z]
  · rw [integerElementaryVariable,if_neg h,dif_neg hkn,map_zero]
    have t : n<k := by omega
    unfold esymm
    rw [powersetCard_eq_empty.mpr (by simpa using t),sum_empty]

theorem integerPowerSum_eval (n m : ℕ) :
    eval₂Hom C (fun i : Fin n => esymm (Fin n) ℤ (i.val+1)) (integerPowerSum n m)=
      psum (Fin n) ℤ m := by
  let f : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) ℤ :=
    eval₂Hom C (fun i : Fin n => esymm (Fin n) ℤ (i.val+1))
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases z : m=0
    · subst m
      simp [integerPowerSum,psum]
    · have mp : 0<m := Nat.pos_of_ne_zero z
      have recu := psum_eq_mul_esymm_sub_sum (Fin n) ℤ m mp
      rw [integerPowerSum,dif_neg z]
      change f (_-_) = _
      rw [map_sub,map_mul,map_mul,map_pow,map_neg,map_one,map_natCast]
      have E i : f (integerElementaryVariable n i)=esymm (Fin n) ℤ i :=
        eval_integerElementaryVariable n i
      rw [E, recu,map_sum]
      congr 1
      let F := (antidiagonal m).filter (fun a => 0<a.1 ∧ a.1<m)
      calc
        _ = ∑ a∈F.attach,(-1)^a.val.1*esymm (Fin n) ℤ a.val.1*psum (Fin n) ℤ a.val.2 := by
          apply sum_congr rfl
          intro a _
          have ha := mem_filter.mp a.property
          have s := mem_antidiagonal.mp ha.1
          have small : a.val.2<m := by omega
          rw [map_mul,map_mul,map_pow,map_neg,map_one,E,show f (integerPowerSum n a.val.2) =
            psum (Fin n) ℤ a.val.2 from ih _ small]
        _ = ∑ a∈F,(-1)^a.1*esymm (Fin n) ℤ a.1*psum (Fin n) ℤ a.2 :=
          Finset.sum_attach F (fun a => (-1)^a.1*esymm (Fin n) ℤ a.1*psum (Fin n) ℤ a.2)
        _ = _ := rfl

#print axioms integerPowerSum_eval
end VolumePaper.FixedEnd
