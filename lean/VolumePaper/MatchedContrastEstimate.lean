import VolumePaper.MatchedRayAssembly
import VolumePaper.RidgeSquareEstimate
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith

namespace VolumePaper.MatchedRay
open VolumePaper.Model Polynomial

/-- Constants for the positive-contrast test follow from the exact matched
ODE and two logarithmic-curvature bounds. The hypotheses express the whole
range needed for its growing-count application. -/
theorem mean_of_log_curvature {q d : ℕ} (hd : 1 ≤ d) (hq : d ≤ q)
    {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hqt : (q:ℝ)*t ≤ 1)
    (hs : 1 ≤ (d:ℝ)*q*t)
    (hcurv : let Z := meanPolynomial q d
      let Y := Z.derivative.eval t / Z.eval t
      Y^2 - Y/t ≤ Z.derivative.derivative.eval t / Z.eval t ∧
        Z.derivative.derivative.eval t / Z.eval t ≤ Y^2) :
    let Z := meanPolynomial q d
    let Y := Z.derivative.eval t / Z.eval t
    let N := Real.sqrt ((d:ℝ)*q/t)
    N/8 ≤ Y ∧ Y ≤ 2*N := by
  let Z := meanPolynomial q d
  let Y := Z.derivative.eval t / Z.eval t
  let Q := (q:ℝ)
  let D := (d:ℝ)
  let N := Real.sqrt (D*Q/t)
  let M := D*(Q+1)
  let c := t*(1+t)
  let a := 1+(2+Q-D)*t
  let G := Z.derivative.derivative.eval t / Z.eval t
  change Y^2 - Y/t ≤ G ∧ G ≤ Y^2 at hcurv
  change N/8 ≤ Y ∧ Y ≤ 2*N
  have hD : 1 ≤ D := by dsimp [D]; exact_mod_cast hd
  have hQ : D ≤ Q := by dsimp [D,Q]; exact_mod_cast hq
  change Q*t ≤ 1 at hqt
  change 1 ≤ D*Q*t at hs
  have hDQ : 0 < D*Q := mul_pos (by linarith) (by linarith)
  have hZ := mean_positive (k := q) (d := d) ht
  have hY : 0 ≤ Y := (div_pos (mean_derivative_positive (k := q) (by omega : 0<d) ht) hZ).le
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hN2 : N^2 = D*Q/t := Real.sq_sqrt (div_nonneg hDQ.le ht.le)
  have hNt : t*N^2 = D*Q := by
    rw [hN2]
    field_simp
  have hc : 0 < c := mul_pos ht (by linarith)
  have hODE : c*G + a*Y = M := by
    have H := congrArg (Polynomial.eval t) (mean_polynomial_ode q d)
    simp only [eval_mul, eval_add, eval_X, eval_one, eval_C] at H
    change c*(Z.derivative.derivative.eval t/Z.eval t) +
      a*(Z.derivative.eval t/Z.eval t) = M
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact (div_eq_iff hZ.ne').mpr (by simpa only [c, a, D, Q, Z, M, add_comm t 1] using H)
  have hu : M ≤ c*Y^2 + a*Y := by
    rw [← hODE]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hcurv.2 hc.le) _
  have hl : t*Y^2 ≤ M := by
    have H := mul_le_mul_of_nonneg_left hcurv.1 hc.le
    have e : c*(Y/t) = (1+t)*Y := by dsimp [c]; field_simp
    have hp : 0 ≤ (a-(1+t))*Y := by
      apply mul_nonneg _ hY
      have H := mul_nonneg (show 0≤1+Q-D by linarith) ht.le
      dsimp [a] at *
      linarith only [H]
    have hp' : 0 ≤ (c-t)*Y^2 := by
      apply mul_nonneg _ (sq_nonneg _)
      dsimp [c]
      nlinarith only [sq_nonneg t]
    nlinarith only [hODE, H, e, hp, hp']
  have hm : M ≤ 2*(D*Q) := by
    have H := mul_le_mul_of_nonneg_left (show Q+1≤2*Q by linarith) (show 0≤D by linarith)
    dsimp [M]
    nlinarith only [H]
  have hNle : N ≤ D*Q := by
    by_contra! H
    have H' := mul_pos (sub_pos.mpr H) (add_pos_of_pos_of_nonneg hDQ hN)
    have H'' := mul_nonneg (show 0≤D*Q*t-1 by linarith only [hs]) hDQ.le
    nlinarith only [mul_pos ht H', H'', hNt]
  have ha : a ≤ 4 := by
    have H := mul_nonneg (show 0≤D by linarith) ht.le
    dsimp [a]
    nlinarith only [hqt, ht1, H]
  have hcle : c ≤ 2*t := by
    have H := mul_le_mul_of_nonneg_left (show 1+t≤2 by linarith) ht.le
    simpa only [c, mul_comm t 2] using H
  constructor
  · by_contra! H
    have e₁ := mul_le_mul_of_nonneg_right ha hY
    have e₂ := mul_le_mul_of_nonneg_right hcle (sq_nonneg Y)
    have e₃ := mul_nonneg (sub_nonneg.mpr H.le) (add_nonneg (show 0≤N/8 by linarith) hY)
    have e₄ := mul_nonneg ht.le e₃
    have hm' : D*Q ≤ M := by dsimp [M]; nlinarith only [hD]
    nlinarith only [hu, e₁, e₂, e₄, hm', H, hNt, hNle, hDQ]
  · by_contra! H
    have e := mul_pos (sub_pos.mpr H) (add_pos_of_pos_of_nonneg
      (lt_of_le_of_lt (by linarith : 0≤2*N) H) (by linarith : 0≤2*N))
    nlinarith only [mul_pos ht e, hl, hm, hNt, hDQ]

end VolumePaper.MatchedRay
