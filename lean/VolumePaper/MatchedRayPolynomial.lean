import VolumePaper.MeanLimit
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace VolumePaper.MatchedRay
open Polynomial Finset
open VolumePaper.Model (elementary)
open scoped BigOperators

noncomputable def fullPolynomial (k d : ℕ) : ℝ[X] := X^k * (X+1)^d
noncomputable def meanPolynomial (k d : ℕ) : ℝ[X] :=
  hasseDeriv k (fullPolynomial k d)

private theorem first_eq (k d : ℕ) :
    X*(X+1)*(fullPolynomial k d).derivative =
      (C (k : ℝ) + C ((k : ℝ)+d)*X) * fullPolynomial k d := by
  have hX : (X : ℝ[X]) * derivative (X^k) = C (k : ℝ) * X^k := by
    cases k with
    | zero => simp
    | succ k =>
      rw [derivative_X_pow]
      simp only [Nat.add_sub_cancel, Nat.cast_succ, C_add, C_1, pow_succ]
      ring
  have hY : (X+1 : ℝ[X]) * derivative ((X+1)^d) = C (d : ℝ) * (X+1)^d := by
    cases d with
    | zero => simp
    | succ d =>
      rw [derivative_pow]
      simp only [derivative_add, derivative_X, derivative_one, add_zero,
        Nat.add_sub_cancel, Nat.cast_succ, C_add, C_1, pow_succ, mul_one]
      ring
  unfold fullPolynomial
  rw [derivative_mul]
  calc
    _ = (X * derivative (X^k)) * ((X+1)*(X+1)^d) +
        (X+1) * derivative ((X+1)^d) * (X*X^k) := by ring
    _ = _ := by rw [hX,hY,map_add]; ring

private theorem differentiated_eq (k d i : ℕ) :
    let Q := derivative^[i] (fullPolynomial k d)
    X*(X+1)*Q.derivative.derivative +
      (C (1-(k:ℝ)+i) + C (2-((k:ℝ)+d)+2*i)*X)*Q.derivative =
      C (((i:ℝ)+1)*((k:ℝ)+d-i))*Q := by
  induction i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, add_zero, mul_zero, zero_add, sub_zero, one_mul]
    have h := congrArg Polynomial.derivative (first_eq k d)
    simp only [derivative_mul, derivative_add, derivative_C, derivative_X,
      derivative_one, add_zero, zero_add, zero_mul, mul_one, one_mul] at h
    linear_combination (norm := skip) h
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
    ring
  | succ i ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    have h := congrArg Polynomial.derivative ih
    simp only [derivative_mul, derivative_add, derivative_C, derivative_X,
      derivative_one, add_zero, zero_add, zero_mul, mul_one, one_mul] at h
    simp only [Nat.cast_succ, show (1-(k:ℝ)+(i+1)) = (1-(k:ℝ)+i)+1 by ring,
      show (2-((k:ℝ)+d)+2*(i+1)) = (2-((k:ℝ)+d)+2*i)+2 by ring, map_add,
      C_1, C_ofNat]
    have hc : (((i:ℝ)+1+1)*((k:ℝ)+d-(i+1))) =
        ((i+1)*((k:ℝ)+d-i)) - (2-((k:ℝ)+d)+2*i) := by ring
    rw [hc, map_sub]
    linear_combination (norm := skip) h
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
    ring

/-- The Jacobi differential equation for the actual finite matched mean polynomial. -/
theorem mean_polynomial_ode (k d : ℕ) :
    let Z := meanPolynomial k d
    X*(X+1)*Z.derivative.derivative +
      (1 + C (2+(k:ℝ)-d)*X)*Z.derivative = C ((d:ℝ)*(k+1))*Z := by
  let Z := meanPolynomial k d
  have hf : C (k.factorial : ℝ) * Z = derivative^[k] (fullPolynomial k d) := by
    rw [← Polynomial.smul_eq_C_mul]
    simpa [Z, meanPolynomial, Nat.cast_smul_eq_nsmul] using
      congrFun (factorial_smul_hasseDeriv (R := ℝ) (k := k)) (fullPolynomial k d)
  have h := differentiated_eq k d k
  dsimp only at h
  rw [← hf] at h
  simp only [derivative_mul, derivative_C, zero_mul, zero_add,
    show 1-(k:ℝ)+k=1 by ring, C_1, show 2-((k:ℝ)+d)+2*k=2+k-d by ring,
    show ((k:ℝ)+1)*((k:ℝ)+d-k)=d*(k+1) by ring] at h
  have hs : C (k.factorial : ℝ) ≠ (0:ℝ[X]) := by
    exact Polynomial.C_ne_zero.mpr (by exact_mod_cast Nat.factorial_ne_zero k)
  change X*(X+1)*Z.derivative.derivative + (1+C (2+(k:ℝ)-d)*X)*Z.derivative =
    C ((d:ℝ)*(k+1))*Z
  apply mul_left_cancel₀ hs
  linear_combination h

private theorem hasse_derivative (Q : ℝ[X]) (k : ℕ) :
    (hasseDeriv k Q).derivative = C ((k:ℝ)+1) * hasseDeriv (k+1) Q := by
  ext j
  simp only [coeff_derivative, hasseDeriv_coeff, coeff_C_mul]
  rw [show j+1+k=j+k+1 by omega, show j+(k+1)=j+k+1 by omega]
  have H : (((j+k:ℕ):ℝ)+1) * ((j+k).choose k : ℝ) =
      ((j+k+1).choose (k+1) : ℝ) * ((k:ℝ)+1) := by
    exact_mod_cast Nat.succ_mul_choose_eq (j+k) k
  push_cast at H
  have H' : (((j+k+1).choose k : ℕ):ℝ)*(j+1) =
      ((j+k+1).choose (k+1) : ℝ)*((k:ℝ)+1) := by
    have hp := Nat.choose_mul_succ_eq (j+k) k
    have hp' : ((j+k:ℕ):ℝ)+1 > 0 := by positivity
    have hsub : j+k+1-k=j+1 := by omega
    rw [hsub] at hp
    have Cc : ((j+k).choose k : ℝ)*((j:ℝ)+k+1) =
      ((j+k+1).choose k : ℝ)*((j:ℝ)+1) := by exact_mod_cast hp
    nlinarith only [H, Cc]
  linear_combination Q.coeff (j+k+1) * H'

private theorem fullPolynomial_as_product {n k d : ℕ} (S : Finset (Fin n))
    (hs : S.card = d) (hn : k+d=n) :
    fullPolynomial k d = ∏ i : Fin n, ((X : ℝ[X])+C (if i ∈ S then 1 else 0)) := by
  classical
  rw [← Finset.prod_mul_prod_compl S]
  have hp : (∏ i ∈ S, ((X : ℝ[X])+C (if i ∈ S then 1 else 0))) = (X+1)^d := by
    rw [← hs, ← Finset.prod_const]
    exact Finset.prod_congr rfl (by intro i hi; simp [hi])
  have hcp : Sᶜ.card=k := by rw [Finset.card_compl, Fintype.card_fin, hs]; omega
  have hq : (∏ i ∈ Sᶜ, ((X : ℝ[X])+C (if i ∈ S then 1 else 0))) = X^k := by
    rw [← hcp, ← Finset.prod_const]
    exact Finset.prod_congr rfl (by intro i hi; simp [Finset.mem_compl.mp hi])
  rw [hp,hq,fullPolynomial,mul_comm]

private theorem hasse_product_eval {n j : ℕ} (hjn : j ≤ n) (a : Fin n → ℝ) (t : ℝ) :
    (hasseDeriv j (∏ i : Fin n, ((X : ℝ[X])+C (a i)))).eval t =
      elementary (fun i => t+a i) (n-j) := by
  classical
  rw [← taylor_coeff]
  change ((taylorAlgHom t) (∏ i : Fin n, ((X : ℝ[X])+C (a i)))).coeff j = _
  rw [map_prod]
  have hshift : ∀ i : Fin n, (taylorAlgHom t) ((X : ℝ[X])+C (a i)) = C (t+a i)+X := by
    intro i
    change taylor t (X+C (a i)) = _
    simp [map_add, add_assoc, add_comm, add_left_comm]
  simp_rw [hshift]
  rw [Fintype.prod_add]
  simp only [Finset.prod_const] -- collect coefficients below
  simp only [finsetSum_coeff, ← map_prod, coeff_C_mul, coeff_X_pow]
  have hfilter : (Finset.univ : Finset (Finset (Fin n))).filter (fun s => sᶜ.card=j) =
      (Finset.univ : Finset (Fin n)).powersetCard (n-j) := by
    ext s
    simp only [mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ,
      card_compl,Fintype.card_fin]
    have hn := s.card_le_univ
    simp only [card_univ,Fintype.card_fin] at hn
    omega
  unfold elementary
  rw [← hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hh : sᶜ.card = j
  · simp [hh]
  · simp [hh, Ne.symm hh]

/-- Exact value of the matched mean polynomial at any finite contrast. -/
theorem mean_eval {n k d : ℕ} (S : Finset (Fin n)) (hs : S.card=d)
    (hn : k+d=n) (t : ℝ) :
    (meanPolynomial k d).eval t = elementary (fun i => t+if i∈S then 1 else 0) d := by
  rw [meanPolynomial, fullPolynomial_as_product S hs hn, hasse_product_eval (by omega)]
  congr 1
  omega

/-- The derivative is the exact normalizing numerator, with the extra k+1. -/
theorem mean_derivative_eval {n k d : ℕ} (hd : 0 < d) (S : Finset (Fin n))
    (hs : S.card=d) (hn : k+d=n) (t : ℝ) :
    (meanPolynomial k d).derivative.eval t =
      (k+1:ℝ)*elementary (fun i => t+if i∈S then 1 else 0) (d-1) := by
  rw [meanPolynomial, hasse_derivative, eval_mul, eval_C,
      fullPolynomial_as_product S hs hn, hasse_product_eval (by omega)]
  congr 2
  omega

end VolumePaper.MatchedRay
