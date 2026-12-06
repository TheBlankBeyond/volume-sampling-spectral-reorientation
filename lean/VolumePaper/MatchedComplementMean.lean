import VolumePaper.MatchedRayAssembly
import VolumePaper.MatchedComplementGeneral
import Mathlib.Tactic.LinearCombination

namespace VolumePaper.MatchedRay
open VolumePaper.Model Polynomial

private theorem coeff_zero_mean (k d : ℕ) : (meanPolynomial k d).coeff 0 = 1 := by
  rw [meanPolynomial, hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
    fullPolynomial, coeff_X_pow_mul']
  simp [coeff_zero_eq_eval_zero]

private theorem coefficient_ode {Q : ℝ[X]} {a M : ℝ}
    (h : X*(X+1)*Q.derivative.derivative + (1+C a*X)*Q.derivative = C M * Q)
    (j : ℕ) : ((j:ℝ)+1)^2 * Q.coeff (j+1) = (M - (j:ℝ)*((j:ℝ)-1+a))*Q.coeff j := by
  have H := congrArg (fun p : ℝ[X] => p.coeff j) h
  have eq : X*(X+1)*Q.derivative.derivative + (1+C a*X)*Q.derivative =
      X*(X*Q.derivative.derivative) + X*Q.derivative.derivative +
        Q.derivative + C a*(X*Q.derivative) := by ring
  rw [eq] at H
  cases j with
  | zero => simpa [coeff_derivative] using H
  | succ j =>
    cases j with
    | zero =>
      norm_num [coeff_derivative] at H ⊢
      linarith
    | succ j =>
      simp only [coeff_add, coeff_X_mul, coeff_C_mul, Nat.add_sub_cancel,
        coeff_derivative, Nat.cast_succ] at H
      push_cast
      linarith only [H]

private theorem ode_unique {P Q : ℝ[X]} {a M : ℝ}
    (hP : X*(X+1)*P.derivative.derivative + (1+C a*X)*P.derivative = C M * P)
    (hQ : X*(X+1)*Q.derivative.derivative + (1+C a*X)*Q.derivative = C M * Q)
    (h0 : P.coeff 0 = Q.coeff 0) : P = Q := by
  ext j
  induction j with
  | zero => exact h0
  | succ j ih =>
    have h := coefficient_ode hP j
    have h' := coefficient_ode hQ j
    rw [ih, ← h'] at h
    apply mul_left_cancel₀ (by positivity : ((j:ℝ)+1)^2 ≠ 0)
    exact h

private theorem factor_deriv (r : ℕ) :
    (X+1)*derivative ((X+1:ℝ[X])^r) = C (r:ℝ)*(X+1)^r := by
  cases r with
  | zero => simp
  | succ r =>
    rw [derivative_pow]
    simp only [derivative_add, derivative_X, derivative_one, add_zero,
      Nat.add_sub_cancel, mul_one, pow_succ]
    rw [C_eq_natCast]
    ring

theorem matched_mean_complement_factor (d r : ℕ) :
    meanPolynomial d (d+r) = (X+1)^r * meanPolynomial (d+r) d := by
  let Q := meanPolynomial (d+r) d
  let G := (X+1:ℝ[X])^r
  let a := (2:ℝ)+r
  let b := (2:ℝ)-r
  let M := (d:ℝ)*((d:ℝ)+r+1)
  let N := ((d:ℝ)+r)*((d:ℝ)+1)
  have hQ : X*(X+1)*Q.derivative.derivative + (1+C a*X)*Q.derivative = C M * Q := by
    have H := mean_polynomial_ode (d+r) d
    simpa [Q,a,M,show (2:ℝ)+((d:ℝ)+r)-d=2+r by ring] using H
  have hg : (X+1)*G.derivative = C (r:ℝ)*G := factor_deriv r
  have hgg : (X+1)*G.derivative.derivative = C ((r:ℝ)-1)*G.derivative := by
    have H := congrArg derivative hg
    simp only [derivative_mul, derivative_add, derivative_X, derivative_one, derivative_C,
      add_zero, one_mul, zero_mul, zero_add, map_sub, C_1] at H ⊢
    linear_combination H
  apply ode_unique (a := b) (M := N)
  · have H := mean_polynomial_ode d (d+r)
    simpa [b,N,show 2+(d:ℝ)-((d:ℝ)+r)=2-r by ring] using H
  · have hb : C b = (2:ℝ[X])-C (r:ℝ) := by simp [b, map_sub, map_ofNat]
    have ha : C a = (2:ℝ[X])+C (r:ℝ) := by simp [a, map_add, map_ofNat]
    have hm : C N = C M + C (r:ℝ) := by rw [← map_add]; congr 1; dsimp [M,N]; ring
    simp only [derivative_mul, derivative_add, map_sub, C_1] at *
    rw [ha] at hQ
    rw [hb,hm]
    linear_combination G*hQ + Q*(X*hgg+hg) + 2*X*Q.derivative*hg
  · rw [coeff_zero_mean, mul_coeff_zero]
    rw [coeff_zero_mean]
    simp [coeff_zero_eq_eval_zero]

theorem matched_complement_y {n d q : ℕ} (hn : d+q=n) (hd : 0<d) (hq : d≤q)
    (e : Fin d ↪ Fin n) {t : ℝ} (ht : 0<t) :
    y (complementSpectrum e t) d = ((q:ℝ)-d)/(1+t) + y (matchedSpectrum e t) q := by
  obtain ⟨f,hf⟩ := exists_complement_embedding e
  have hf' : n-d=q := by omega
  subst q
  rw [hf t, matched_y_eq hn (by omega) f ht,
    matched_y_eq (show n-d+d=n by omega) hd e ht]
  let r := n-d-d
  have hr : n-d=d+r := by dsimp [r]; omega
  rw [hr, matched_mean_complement_factor, derivative_mul]
  let G := (X+1:ℝ[X])^r
  let Q := meanPolynomial (d+r) d
  have hG : 0 < G.eval t := by simp [G]; positivity
  have qt : 0 < Q.eval t := mean_positive ht
  have h := congrArg (eval t) (factor_deriv r)
  simp only [eval_mul, eval_add, eval_X, eval_one, eval_C] at h
  change (t+1)*G.derivative.eval t = (r:ℝ)*G.eval t at h
  have hcast : ((d+r:ℕ):ℝ)-d=r := by push_cast; ring
  simp only [eval_add,eval_mul,hcast]
  change (G.derivative.eval t*Q.eval t+G.eval t*Q.derivative.eval t) /
    (G.eval t*Q.eval t) = (r:ℝ)/(1+t) + Q.derivative.eval t/Q.eval t
  have hp : 1+t ≠ 0 := by linarith
  field_simp [hG.ne',qt.ne',hp]
  linear_combination Q.eval t * h

end VolumePaper.MatchedRay
