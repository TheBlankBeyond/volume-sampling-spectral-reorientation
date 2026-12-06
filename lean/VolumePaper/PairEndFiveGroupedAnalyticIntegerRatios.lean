import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace VolumePaper.PairEnd.FiveGroupedAnalytic.IntegerTarget

theorem absolute_ratio (c h u v d : ℚ) (hc : 0<c) (hh : 0≤h) (hu : 0≤u) (hd : 0<d) :
    3*((c/d*(c/d+u/d^2)+h/d*(c/d*(u/d^2)+v/d^3))/
      (c/d*(c/d+1)+h/d*(c/d+u/d^2)))=
    3*(c*(c*d+u)*d+h*(c*u+v))/(d*(c*(c+d)*d+h*(c*d+u))) := by
  have h1 : 0<c/d*(c/d+1)+h/d*(c/d+u/d^2) := by positivity
  have h2 : 0<d*(c*(c+d)*d+h*(c*d+u)) := by positivity
  apply (eq_div_iff h2.ne').mpr
  rw [mul_assoc,div_mul_eq_mul_div, mul_div_assoc', div_eq_iff h1.ne']
  field_simp
  <;> ring

theorem relative_ratio (c h u l d dl : ℚ) (hc : 0<c) (hh : 0≤h) (hu : 0≤u) (hl : 0≤l)
    (hd : 0<d) (hd' : 0<dl) :
    let L := h/d*(1+(l/dl)/(c/d))/(1+c/d)
    let Ln := h*(c*dl+l*d)
    let Ld := c*dl*(d+c)
    3*(c/d+u/d^2)/(1+c/d)*((1+2*L/3)/(1+L))=
      (c*d+u)*(3*Ld+2*Ln)/(d*(d+c)*(Ld+Ln)) := by
  let ln := h*(c*dl+l*d)
  let ld := c*dl*(d+c)
  let L := h/d*(1+(l/dl)/(c/d))/(1+c/d)
  change 3*(c/d+u/d^2)/(1+c/d)*((1+2*L/3)/(1+L))=(c*d+u)*(3*ld+2*ln)/(d*(d+c)*(ld+ln))
  have ldp : 0<ld := by dsimp [ld];positivity
  have lnp : 0≤ln := by dsimp [ln];positivity
  have lq : L=ln/ld := by
    dsimp [L,ln,ld]
    field_simp
    <;> ring
  rw [lq]
  have p1 : 0<1+ln/ld := by positivity
  have p2 : 0<1+c/d := by positivity
  have p3 : 0<ld+ln := by positivity
  have p4 : 0<d+c := by positivity
  field_simp
  <;> ring

end VolumePaper.PairEnd.FiveGroupedAnalytic.IntegerTarget
