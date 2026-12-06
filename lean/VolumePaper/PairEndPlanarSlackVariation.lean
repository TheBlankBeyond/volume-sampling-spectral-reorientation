import VolumePaper.PairEndPlanarClusters
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Field

namespace VolumePaper.PairEnd
open Finset Real
open scoped BigOperators
noncomputable section

private theorem sum_two_means {ι : Type*} [Fintype ι] (u v : ι→ℝ) :
    (∑ i : ι,∑ j : ι,(u i+u j+v i+v j)) =
    2*(Fintype.card ι:ℝ)*((∑ i,u i)+(∑ i,v i)) := by
  classical
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,←mul_sum]
  ring

/-- The two differences of slack means cancel inverse leverage.
Their exact tangent lower bound converts to an angular variation bound
with the same coefficient as the ordinary (unweighted) mean slack. -/
theorem angular_variation_from_slack {ι : Type*} [Fintype ι] [Nonempty ι]
    (θ u v : ι→ℝ) (T δ : ℝ) (Tp : 0<T) (δp : 0≤δ)
    (up : ∀i,0≤u i) (vp : ∀i,0≤v i)
    (tangent : ∀ i j,T*|θ i-θ j|≤|(u i-u j)-(v i-v j)|)
    (diam : ∀ i j,|θ i-θ j|≤δ) :
    ∑ i,∑ j,(θ i-θ j)^2 ≤
      (2*δ/T)*(Fintype.card ι:ℝ)*((∑ i,u i)+(∑ i,v i)) := by
  have each (i j : ι) : T*(θ i-θ j)^2≤δ*(u i+u j+v i+v j) := by
    have total : |(u i-u j)-(v i-v j)|≤u i+u j+v i+v j :=
      abs_le.mpr ⟨by linarith only [up i,up j,vp i,vp j],by linarith only [up i,up j,vp i,vp j]⟩
    have raw := mul_le_mul (diam i j) ((tangent i j).trans total)
      (mul_nonneg Tp.le (abs_nonneg _)) δp
    rw [show |θ i-θ j| * (T * |θ i-θ j|) = T*(θ i-θ j)^2 by
      rw [←sq_abs]; ring] at raw
    exact raw
  have full := sum_le_sum (s:=univ) (fun i (_ : i∈univ) =>
    sum_le_sum (s:=univ) (fun j (_ : j∈univ) => each i j))
  simp_rw [←mul_sum] at full
  rw [sum_two_means] at full
  have H : (∑ i,∑ j,(θ i-θ j)^2) ≤
      (2*δ*(Fintype.card ι:ℝ)*((∑ i,u i)+(∑ i,v i)))/T :=
    (le_div_iff₀ Tp).mpr (by nlinarith only [full])
  convert H using 1 <;> ring

/-- Squared norm deficit of the leverage-weighted mean direction is
exactly the weighted mean of the cross cosine deficits. -/
theorem circle_mean_norm_deficit {ι : Type*} [Fintype ι]
    (θ q : ι→ℝ) (q1 : ∑i,q i=1) :
    let X := ∑i,q i*cos (θ i)
    let Y := ∑i,q i*sin (θ i)
    1-(X^2+Y^2)=∑ i,∑ j,q i*q j*(1-cos (θ i-θ j)) := by
  simp_rw [cos_sub, mul_sub,mul_add]
  have e (f : ι→ℝ) : (∑ i,∑ j,(q i*q j)*(f i*f j))=(∑i,q i*f i)^2 := by
    simp_rw [show ∀i j,(q i*q j)*(f i*f j)=(q i*f i)*(q j*f j) by intro i j; ring]
    simp_rw [←mul_sum,←sum_mul,pow_two]
  simp_rw [sum_sub_distrib,sum_add_distrib]
  rw [e _,e _]
  have qTotal : (∑ i,∑ j,q i*q j)=1 := by
    simp_rw [←mul_sum,q1,mul_one]
    exact q1
  simp only [mul_one,qTotal]

/-- Any normalized nonnegative average of unit directions in the same
short arc has squared norm deficit at most δ²/2. -/
theorem circle_mean_diameter_deficit {ι : Type*} [Fintype ι]
    (θ q : ι→ℝ) (q1 : ∑i,q i=1) (q0 : ∀i,0≤q i)
    (δ : ℝ) (diam : ∀i j,|θ i-θ j|≤δ) :
    let X := ∑i,q i*cos (θ i)
    let Y := ∑i,q i*sin (θ i)
    0≤1-(X^2+Y^2) ∧ 1-(X^2+Y^2)≤δ^2/2 := by
  dsimp only
  rw [circle_mean_norm_deficit θ q q1]
  constructor
  · exact sum_nonneg (fun i _ => sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (q0 i) (q0 j)) (sub_nonneg.mpr (Real.cos_le_one _))))
  · have b (i j) : 1-cos (θ i-θ j)≤δ^2/2 := by
      have H : 1-(θ i-θ j)^2/2≤cos (θ i-θ j) := Real.one_sub_sq_div_two_le_cos
      have N := pow_le_pow_left₀ (abs_nonneg _) (diam i j) 2
      rw [sq_abs] at N
      linarith only [H,N]
    have S := sum_le_sum (s:=univ) (fun i (_ : i∈univ) => sum_le_sum (s:=univ)
      (fun j (_ : j∈univ) => mul_le_mul_of_nonneg_left (b i j) (mul_nonneg (q0 i) (q0 j))))
    simpa only [←sum_mul,←mul_sum,q1,mul_one,one_mul] using S

/-- If row weights relative to the uniform distribution are each at
most ρ, the within-group mean loses at most the verified
weighted-variation factor ρ²·δ/T times its two mean slacks. -/
theorem circle_weighted_slack_deficit {ι : Type*} [Fintype ι] [Nonempty ι]
    (θ u v q : ι→ℝ) (T δ r : ℝ) (Tp : 0<T) (δp : 0≤δ) (rp : 0≤r)
    (up : ∀i,0≤u i) (vp : ∀i,0≤v i) (qp : ∀i,0≤q i) (q1 : ∑i,q i=1)
    (qmax : ∀ i,q i≤r/(Fintype.card ι:ℝ))
    (tangent : ∀ i j,T*|θ i-θ j|≤|(u i-u j)-(v i-v j)|)
    (diam : ∀ i j,|θ i-θ j|≤δ) :
    let X := ∑i,q i*cos (θ i)
    let Y := ∑i,q i*sin (θ i)
    1-(X^2+Y^2) ≤ r^2*δ/T*((∑ i,u i)+(∑ i,v i))/(Fintype.card ι:ℝ) := by
  let d : ℝ := Fintype.card ι
  have dp : 0<d := Nat.cast_pos.mpr (Fintype.card_pos (α:=ι))
  have each (i j : ι) : q i*q j*(1-cos (θ i-θ j))≤(r/d)^2*((θ i-θ j)^2/2) := by
    have H : 1-(θ i-θ j)^2/2≤cos (θ i-θ j) := Real.one_sub_sq_div_two_le_cos
    have H' : 1-cos (θ i-θ j)≤(θ i-θ j)^2/2 := by linarith only [H]
    rw [pow_two (r/d)]
    exact mul_le_mul (mul_le_mul (qmax i) (qmax j) (qp j) (div_nonneg rp dp.le))
      H' (by linarith only [Real.cos_le_one (θ i-θ j)]) (mul_nonneg (div_nonneg rp dp.le) (div_nonneg rp dp.le))
  have X := sum_le_sum (s:=univ) (fun i (_ : i∈univ) =>
    sum_le_sum (s:=univ) (fun j (_ : j∈univ) => each i j))
  simp_rw [←mul_sum,←sum_div] at X
  have variation := angular_variation_from_slack θ u v T δ Tp δp up vp tangent diam
  dsimp only
  rw [circle_mean_norm_deficit θ q q1]
  refine X.trans ?_
  have H := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right variation (by norm_num : (0:ℝ)≤2)) (sq_nonneg (r/d))
  refine H.trans_eq ?_
  change (r/d)^2*(2*δ/T*d*((∑ i,u i)+(∑ i,v i))/2)=r^2*δ/T*((∑ i,u i)+(∑ i,v i))/d
  field_simp [dp.ne',Tp.ne'] <;> ring

#print axioms angular_variation_from_slack
#print axioms circle_weighted_slack_deficit
end
end VolumePaper.PairEnd
