import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VolumeOccupancy

/-- Repeated multiplicities in the three-direction frame equation produce a quadratic. -/
theorem root_quadratic (h l z : ℝ) (hh : 0 < h) (hl : 0 < l) (hz : 0 < z) :
    2*h/(z+2*h)+l/(z+2*l)=1 ↔ z^2+l*z-2*h*l=0 := by
  have h₁ : z+2*h ≠ 0 := by linarith
  have h₂ : z+2*l ≠ 0 := by linarith
  field_simp [h₁,h₂]
  constructor <;> intro H <;> nlinarith

/-- The quadratic discriminant gives an exact rationalized rounding loss. -/
theorem rounding_loss (n d z : ℝ)
    (hz : z^2+((n+2*d)/3)*z-2*((n-d)/3)*((n+2*d)/3)=0) :
    (n/3-z)*(4*n+4*d+6*z)=8*d^2/3 := by
  nlinarith [hz]

/-- Exact relation between the two full constants whenever both reach the matched boundary. -/
theorem boundary_affine (n z a b : ℝ)
    (ha : 3*(n-2)*a=2*n-4+z) (hb : 2*(n-1)*b=n+z) :
    3*(n-2)*a-2*(n-1)*b=n-4 := by linarith

#print axioms root_quadratic
#print axioms rounding_loss
#print axioms boundary_affine
end VolumeOccupancy
