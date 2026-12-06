import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Real.Basic

namespace VolumeCampaignIII

/-- Pointwise Riccati comparison in the projector ridge theorem, with the
strict forcing term retained before integration. -/
theorem riccati_forcing (c b w M R h Rp hp : ℝ) (hc : 0 < c)
    (hR : w * M ≤ c * (Rp + R^2) + b * R)
    (hh : M = c * (hp + h^2) + b * h) :
    w*(1-w)*h^2 ≤ (Rp-w*hp) + (R+w*h+b/c)*(R-w*h) := by
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [hh] at hR
  have he : c*((R+w*h+b/c)*(R-w*h)) = (c*(R+w*h)+b)*(R-w*h) := by field_simp
  rw [mul_add, he]
  nlinarith only [hR]

/-- The algebraic gap which places the required real triple sign strictly
between the two attainable signs at every interior rank. -/
theorem real_triple_sign_gap (n r : ℝ) (hr : 1 < r) (hn : r+1 < n) :
    (n-2*r)^2*(n-1) < (n-2)^2*r*(n-r) := by
  have hn0 : 0 < n := by linarith
  have hpos : 0 < n^2*(r-1)*(n-r-1) :=
    mul_pos (mul_pos (sq_pos_of_pos hn0) (by linarith)) (by linarith)
  nlinarith only [hpos]

/-- Rank-four obstruction after eliminating the three two-plane equations.
This is the signed expression for the reduced triple equation in the
exceptional axes coordinates. -/
theorem triple_obstruction (A B C s t : ℝ)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hs : 0 < s) (ht : 0 < t) :
    -(s^3) * (A^2+B^2+C^2)/(A*B*C)-3*t^3*(t+1) < 0 := by
  have hp : 0 < s^3*(A^2+B^2+C^2)/(A*B*C) := by positivity
  have hq : 0 < 3*t^3*(t+1) := by positivity
  rw [neg_mul, neg_div]
  linarith only [hp,hq]
/-
    -/

#print axioms riccati_forcing
#print axioms real_triple_sign_gap
#print axioms triple_obstruction
end VolumeCampaignIII


