import VolumePaper.MultiEndWishartReferencePath

namespace VolumePaper.MultiEnd
open Finset Real
open scoped BigOperators

/-- Exact mass and first moment of a truncated geometric profile. -/
theorem geometric_tangent_mass (q : ℝ) (L : ℕ) :
    (1-q)*(∑j∈range L,q^j*(1+(1-q)*j))=
      (1+q)*(1-q^L)-(1-q)*L*q^L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ,mul_add,ih,pow_succ,Nat.cast_add_one]
    ring

theorem geometric_tangent_mass_floor {q : ℝ} (qn : 0≤q) (ql : q<1) (L : ℕ) :
    ((1+q)-(2+(1-q)*L)*exp (-((1-q)*L)))/(1-q)≤∑j∈range L,q^j*(1+(1-q)*j) := by
  have pos := sub_pos.mpr ql
  have base : q≤exp (-(1-q)) := by linarith only [Real.add_one_le_exp (-(1-q))]
  have upper := pow_le_pow_left₀ qn base L
  rw [←Real.exp_nat_mul,show (L:ℝ)*-(1-q) = -((1-q)*L) by ring] at upper
  apply (div_le_iff₀ pos).mpr
  rw [mul_comm _ (1-q),geometric_tangent_mass]
  have z : 0≤1+q+(1-q)*L := by positivity
  have e := exp_pos (-((1-q)*L))
  linarith only [mul_le_mul_of_nonneg_left upper z,
    mul_le_mul_of_nonneg_right ql.le e.le]

theorem log_geometric_profile {a q : ℝ} (ap : 0<a) (qp : 0<q) (j : ℕ) :
    -log a-log ((1/a)*q^j)= -(j:ℝ)*log q := by
  rw [Real.log_mul (one_div_ne_zero ap.ne') (pow_ne_zero _ qp.ne'),Real.log_pow,
    one_div,Real.log_inv]
  ring

/-- A square-root-scale geometric trial gives at least the linear
term (1-q) per additional coordinate along the path. -/
theorem reference_geometric_tangent_floor {s r i j : ℕ} (ij : i≤j) (jr : j<r)
    {q : ℝ} (qp : 0<q) :
    1+(1-q)*(j-i:ℕ)-(j-i:ℕ)*((s:ℝ)/((r:ℝ)-j))≤
      1+chiPathLog (fun k=>sqrt ((r:ℝ)+s-k)) (fun k=>sqrt ((r:ℝ)-(k+1))) i j-
        log ((1/((r:ℝ)+s-i))*q^(j-i)) := by
  have ap : 0<(r:ℝ)+s-i := sub_pos.mpr (by exact_mod_cast (by omega : i<r+s))
  have id := log_geometric_profile ap qp (j-i)
  have floor := rectangular_reference_path_floor (s:=s) ij jr
  have lq := Real.log_le_sub_one_of_pos qp
  linarith only [id,floor,mul_le_mul_of_nonneg_right lq (Nat.cast_nonneg (α:=ℝ) (j-i))]

#print axioms geometric_tangent_mass_floor
#print axioms reference_geometric_tangent_floor
end VolumePaper.MultiEnd

