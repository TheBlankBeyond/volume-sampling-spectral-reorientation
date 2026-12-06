import VolumePaper.MatchedRayAssembly
import VolumePaper.MatchedComplement
import Mathlib.Algebra.Polynomial.Roots

namespace VolumePaper.PairSharp
open Polynomial Finset VolumePaper.Model VolumePaper.MatchedRay
open scoped BigOperators

noncomputable def Y (n : ℕ) (t : ℝ) : ℝ :=
  ((n:ℝ)-1)*(n*t+2)/((n.choose 2:ℝ)*t^2+2*(n-1:ℝ)*t+1)

private noncomputable def quadratic (k : ℕ) : ℝ[X] :=
  C (((k:ℝ)+2)*(k+1)/2)*X^2+C (2*(k+1:ℝ))*X+1

private theorem choose_two (k : ℕ) :
    ((k+2).choose 2 : ℝ) = ((k:ℝ)+2)*(k+1)/2 := by
  have h := Nat.add_one_mul_choose_eq (k+1) 1
  have eq : ((k:ℝ)+2)*(k+1) = ((k+2).choose 2 : ℝ)*2 := by
    exact_mod_cast (by simpa only [Nat.choose_one_right] using h :
      (k+2)*(k+1) = (k+2).choose 2 * 2)
  linarith

private theorem hasse_power_add (k m : ℕ) :
    hasseDeriv k ((X:ℝ[X])^(k+m)) = C (((k+m).choose m):ℝ) * X^m := by
  rw [X_pow_eq_monomial (k+m),hasseDeriv_monomial,← C_mul_X_pow_eq_monomial]
  simp [Nat.choose_symm_add (a:=k) (b:=m)]

private theorem omission_poly (k : ℕ) : meanPolynomial k 2 = quadratic k := by
  have hh : fullPolynomial k 2 = X^(k+2)+(X^(k+1)+X^(k+1))+X^(k+0) := by
    simp only [fullPolynomial,pow_add,pow_zero,pow_one,mul_one]
    ring
  rw [meanPolynomial,hh,map_add,map_add,map_add,hasse_power_add,hasse_power_add,hasse_power_add]
  simp only [quadratic,choose_two,Nat.choose_zero_right,Nat.choose_one_right,
    Nat.cast_one,Nat.cast_add,pow_one,pow_zero,C_1,mul_one]
  simp only [map_mul,map_add,map_one,map_ofNat]
  ring

private theorem shifted_deriv (q : ℕ) :
    derivative ((X+1 : ℝ[X])^(q+1)) = C ((q:ℝ)+1)*(X+1)^q := by
  rw [derivative_pow]
  simp

private theorem selection_poly (q : ℕ) :
    meanPolynomial 2 (q+2) = (X+1)^q * quadratic (q+2) := by
  let P := fullPolynomial 2 (q+2)
  have h := congrFun (factorial_smul_hasseDeriv (R:=ℝ) (k:=2)) P
  change (2:ℕ) • meanPolynomial 2 (q+2) = derivative (derivative P) at h
  rw [two_nsmul] at h
  have first : derivative P = (2*X)*(X+1)^(q+2) +
       X^2*(C (((q:ℝ)+1)+1)*(X+1)^(q+1)) := by
    dsimp only [P,fullPolynomial]
    rw [derivative_mul,shifted_deriv (q+1)]
    simp [derivative_pow,C_ofNat]
  rw [first,derivative_add,derivative_mul,derivative_mul,derivative_mul,derivative_mul,
    shifted_deriv (q+1),shifted_deriv q] at h
  simp only [derivative_C,derivative_ofNat,derivative_X,derivative_X_pow,
    Nat.cast_ofNat, Nat.cast_add,Nat.cast_one,zero_mul,mul_one,zero_add,
    Nat.reduceSubDiff,pow_one] at h
  apply Polynomial.funext
  intro t
  have hh := congrArg (Polynomial.eval t) h
  simp only [quadratic,eval_add,eval_X,eval_pow,eval_mul,eval_C,eval_one,eval_ofNat,
    Nat.cast_add,Nat.cast_ofNat,pow_succ] at hh ⊢
  linear_combination hh/2

private theorem ratio_quadratic (k : ℕ) (t : ℝ) :
    (quadratic k).derivative.eval t / (quadratic k).eval t = Y (k+2) t := by
  simp only [quadratic,Y,choose_two,derivative_add,derivative_mul,derivative_C,
    derivative_one,derivative_X_pow,derivative_X,eval_add,eval_mul,eval_pow,eval_C,
    eval_X,eval_zero,eval_one,Nat.cast_ofNat,Nat.cast_add]
  congr 1 <;> ring

private theorem quadratic_pos (k : ℕ) {t : ℝ} (ht : 0<t) : 0 < (quadratic k).eval t := by
  simp only [quadratic,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_one]
  positivity

private theorem ratio_selection (q : ℕ) {t : ℝ} (ht : 0<t) :
    (meanPolynomial 2 (q+2)).derivative.eval t / (meanPolynomial 2 (q+2)).eval t =
       q/(1+t) + Y (q+4) t := by
  rw [selection_poly,derivative_mul,← ratio_quadratic (q+2)]
  have hq := (quadratic_pos (q+2) ht).ne'
  have hp : t+1≠0 := by linarith
  have hp' : 1+t≠0 := by linarith
  cases q with
  | zero => simp
  | succ q =>
    rw [shifted_deriv]
    simp only [eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_one,Nat.cast_succ,pow_succ]
    field_simp [hq,hp,hp']
    ring

/-- Exact finite-contrast volume mean when two coordinates are omitted. -/
theorem omission_mean {n : ℕ} (hn : 4 ≤ n) (e : Fin 2 ↪ Fin n) {t : ℝ} (ht : 0<t) :
    y (matchedSpectrum e t) (n-2) = Y n t := by
  have hdim : n-2+2=n := by omega
  rw [matched_y_eq hdim (by decide) e ht,omission_poly,ratio_quadratic,hdim]

/-- Exact finite-contrast volume mean when two coordinates are selected. -/
theorem selection_mean {n : ℕ} (hn : 4 ≤ n) (e : Fin (n-2) ↪ Fin n) {t : ℝ} (ht : 0<t) :
    y (matchedSpectrum e t) 2 = ((n:ℝ)-4)/(1+t)+Y n t := by
  rw [matched_y_eq (show 2+(n-2)=n by omega) (by omega) e ht]
  let q := n-4
  have hq : n-2=q+2 := by dsimp [q]; omega
  have hdim : q+4=n := by dsimp [q]; omega
  have hc : (q:ℝ) = (n:ℝ)-4 := by
    have h : ((q+4:ℕ):ℝ) = n := by exact_mod_cast hdim
    push_cast at h; linarith
  rw [hq,ratio_selection q ht,hdim,hc]

/-- The selected-pair formula in the manuscript's rank-two projector coordinates. -/
theorem selection_mean_complement {n : ℕ} (hn : 4 ≤ n) (e : Fin 2 ↪ Fin n)
    {t : ℝ} (ht : 0<t) :
    y (complementSpectrum e t) 2 = ((n:ℝ)-4)/(1+t)+Y n t := by
  obtain ⟨f,hf⟩ := exists_complement_embedding e
  rw [hf t]
  exact selection_mean hn f ht

end VolumePaper.PairSharp
