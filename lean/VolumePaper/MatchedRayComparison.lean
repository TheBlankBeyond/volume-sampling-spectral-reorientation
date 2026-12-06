import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace VolumePaper.MatchedRay
open Polynomial Set

noncomputable def differential (P : ℝ[X]) (a t : ℝ) : ℝ :=
  t * (1 + t) * P.derivative.derivative.eval t +
    (1 + (a + 1) * t) * P.derivative.eval t

/-- Wronskian comparison, including the endpoint where P can vanish.
The integrating numerator is continuous even for singular physical blocks. -/
theorem wronskian_nonneg (P Z : ℝ[X]) (a : ℤ) (b M : ℝ)
    (hM : 0 < M) (hbm : b ≤ M)
    (hZ : ∀ t > 0, 0 < Z.eval t)
    (hP' : ∀ t > 0, 0 ≤ P.derivative.eval t)
    (hZ' : ∀ t > 0, 0 ≤ Z.derivative.eval t)
    (hp : ∀ t > 0, b * P.eval t ≤ differential P (a:ℝ) t)
    (hz : ∀ t > 0, differential Z (a:ℝ) t = M * Z.eval t) {t : ℝ} (ht : 0 < t) :
    0 ≤ Z.eval t * P.derivative.eval t - (b/M) * P.eval t * Z.derivative.eval t := by
  let w := b / M
  let g (x : ℝ) := Z.eval x * P.derivative.eval x - w * P.eval x * Z.derivative.eval x
  let f (x : ℝ) := (x * (1+x)^a) * g x
  have hRP (x : ℝ) (hx : 0≤x) :
      HasDerivAt (fun s : ℝ => (1+s)^a) ((a:ℝ) * (1+x)^(a-1)) x := by
    have hbase : 0 < 1+x := by linarith
    simpa using (hasDerivAt_zpow a (1+x) (Or.inl hbase.ne')).comp x
      ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x))
  have hdiff (x : ℝ) (hx : 0 ≤ x) : DifferentiableAt ℝ f x := by
    have hg := ((Z.hasDerivAt x).mul (P.derivative.hasDerivAt x)).sub
      (((hasDerivAt_const x w).mul (P.hasDerivAt x)).mul (Z.derivative.hasDerivAt x))
    exact (((hasDerivAt_id x).mul (hRP x hx)).mul hg).differentiableAt
  have C : ContinuousOn f (Ici 0) := fun x hx =>
    (hdiff x hx).continuousAt.continuousWithinAt
  have hf : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) C
      (fun x hx => (hdiff x (interior_subset hx)).differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx' : 0 < x := hx
    have hbase : 0 < 1+x := by linarith
    have hg := ((Z.hasDerivAt x).mul (P.derivative.hasDerivAt x)).sub
      (((hasDerivAt_const x w).mul (P.hasDerivAt x)).mul (Z.derivative.hasDerivAt x))
    have hd := ((hasDerivAt_id x).mul (hRP x hx'.le)).mul hg
    change HasDerivAt f _ x at hd
    rw [hd.deriv]
    have hn : 0 ≤ Z.eval x * differential P (a:ℝ) x - w * P.eval x * differential Z (a:ℝ) x := by
      rw [hz x hx']
      have hw : w * M = b := div_mul_cancel₀ b hM.ne'
      have H := mul_le_mul_of_nonneg_left (hp x hx') (hZ x hx').le
      have heqw : w * P.eval x * (M * Z.eval x) = Z.eval x * (b * P.eval x) := by
        rw [← hw]
        ring
      rw [heqw]
      exact sub_nonneg.mpr H
    have he : (1+x)^(a-1) * (1+x) = (1+x)^a := by
      calc
        _ = (1+x)^(a-1) * (1+x)^(1:ℤ) := by rw [zpow_one]
        _ = (1+x)^((a-1)+1) := (zpow_add₀ hbase.ne' _ _).symm
        _ = _ := by rw [sub_add_cancel]
    have hwle : w ≤ 1 := (div_le_one hM).2 hbm
    have hextra : 0 ≤ (1-w) * P.derivative.eval x * Z.derivative.eval x :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hwle) (hP' x hx')) (hZ' x hx')
    have hfac : 0 ≤ (1+x)^(a-1) := (zpow_pos hbase _).le
    dsimp [g, id]
    have heq :
        (1 * (1+x)^a + x * ((a:ℝ) * (1+x)^(a-1))) *
          (Z.eval x * P.derivative.eval x - w * P.eval x * Z.derivative.eval x) +
        (x * (1+x)^a) *
          ((Z.derivative.eval x * P.derivative.eval x +
              Z.eval x * P.derivative.derivative.eval x) -
            ((0 * P.eval x + w * P.derivative.eval x) * Z.derivative.eval x +
              (w * P.eval x) * Z.derivative.derivative.eval x)) =
        (1+x)^(a-1) * (Z.eval x * differential P (a:ℝ) x - w * P.eval x * differential Z (a:ℝ) x +
          x*(1+x)*((1-w)*P.derivative.eval x*Z.derivative.eval x)) := by
      rw [← he]
      unfold differential
      ring
    rw [heq]
    exact mul_nonneg hfac (add_nonneg hn (mul_nonneg (mul_nonneg hx'.le hbase.le) hextra))
  have H := hf (show (0:ℝ) ∈ Ici 0 by simp) (show t ∈ Ici 0 from ht.le) ht.le
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at H
  exact nonneg_of_mul_nonneg_right H (mul_pos ht (zpow_pos (by linarith) _))

end VolumePaper.MatchedRay
