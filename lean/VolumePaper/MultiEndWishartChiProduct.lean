import VolumePaper.MultiEndWishartScalarRate
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

namespace VolumePaper.MultiEnd
open Real Finset
open scoped BigOperators

theorem gamma_integer_product {x : ℝ} (xp : 0<x) (p : ℕ) :
    Gamma (x+p)=Gamma x*(∏j∈range p,(x+j)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.cast_add_one,←add_assoc,Real.Gamma_add_one (by positivity : x+(p:ℝ)≠0),ih,prod_range_succ]
    ring

theorem gamma_integer_inverse {x : ℝ} (p : ℕ) (room : (p:ℝ)<x) :
    Gamma (x-p)*(∏j∈range p,(x-(j+1)))=Gamma x := by
  induction p with
  | zero => simp
  | succ p ih =>
    have small : (p:ℝ)<x := by push_cast at room; linarith
    have z : x-(p+1:ℕ)≠0 := sub_ne_zero.mpr (ne_of_gt room)
    have step := Real.Gamma_add_one z
    rw [Nat.cast_add_one,show x-(p+1)+1=x-p by ring] at step
    rw [Nat.cast_add_one,prod_range_succ,←ih small,step]
    ring

private theorem real_index_sum_two (p : ℕ) : 2*(∑i∈range p,(i:ℝ))=(p:ℝ)*(p-1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_add_one]
    ring
theorem half_chi_positive_product {D : ℝ} (dp : 0<D) (p : ℕ) :
    (∏j∈range p,(1+(2*j:ℝ)/D))≤exp ((p:ℝ)*(p-1)/D) := by
  have each (j : ℕ) : 1+(2*j:ℝ)/D≤exp ((2*j:ℝ)/D) := by linarith only [Real.add_one_le_exp ((2*j:ℝ)/D)]
  have h := prod_le_prod (s:=range p) (fun i _=>by positivity : ∀ i∈range p,0≤1+(2*i:ℝ)/D) (fun i _=>each i)
  apply h.trans_eq
  rw [←exp_sum]
  congr 1
  rw [←sum_div,←mul_sum]
  rw [real_index_sum_two p]

theorem half_chi_negative_product {D : ℝ} (p : ℕ) (room : 2*(p:ℝ)<D) :
    (∏j∈range p,(1-(2*(j+1):ℝ)/D)⁻¹)≤exp ((p:ℝ)*(p+1)/(D-2*p)) := by
  have dp : 0<D := by linarith only [room,Nat.cast_nonneg (α:=ℝ) p]
  have den : 0<D-2*(p:ℝ) := by linarith only [room]
  have each (j : ℕ) (hj : j∈range p) :
      0≤(1-(2*(j+1):ℝ)/D)⁻¹ ∧ (1-(2*(j+1):ℝ)/D)⁻¹≤exp ((2*(j+1):ℝ)/(D-2*p)) := by
    have fit : (j:ℝ)+1≤p := by exact_mod_cast (show j+1≤p from mem_range.mp hj)
    have a : 0<D-2*((j:ℝ)+1) := by linarith only [room,fit]
    have id : (1-(2*(j+1):ℝ)/D)⁻¹=1+(2*(j+1):ℝ)/(D-2*(j+1)) := by
      field_simp
      ring
    rw [id]
    constructor
    · positivity
    · have cost := div_le_div_of_nonneg_left (show 0≤2*((j:ℝ)+1) by positivity) den
        (show D-2*(p:ℝ)≤D-2*((j:ℝ)+1) by linarith only [fit])
      linarith only [cost,Real.add_one_le_exp ((2*(j+1):ℝ)/(D-2*p))]
  apply (prod_le_prod (s:=range p) (fun j hj=>(each j hj).1) (fun j hj=>(each j hj).2)).trans_eq
  rw [←exp_sum]
  congr 1
  rw [←sum_div,←mul_sum,sum_add_distrib]
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
  congr 1
  linarith only [real_index_sum_two p]

#print axioms half_chi_positive_product
#print axioms half_chi_negative_product
end VolumePaper.MultiEnd

