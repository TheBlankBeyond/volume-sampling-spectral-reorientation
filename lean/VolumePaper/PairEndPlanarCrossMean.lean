import VolumePaper.PairEndPlanarRowSlack
import Mathlib.Algebra.BigOperators.Field

namespace VolumePaper.PairEnd
open Finset Real
open scoped BigOperators
noncomputable section

private theorem separated_double_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι→ℝ) (g : κ→ℝ) :
    (∑ i,∑ j,f i*g j)=(∑ i,f i)*(∑j,g j) := by simp_rw [←mul_sum,←sum_mul]

/-- Exact weighted cross-slack identity on the original row groups.
Every reciprocal leverage is averaged against its own original leverage. -/
theorem leverage_weighted_cross_identity {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (t : ι→ℝ) (s : κ→ℝ) (a : ι→ℝ) (b : κ→ℝ)
    (tp : ∀i,0<t i) (sp : ∀j,0<s j) (G : ℝ) :
    let q := fun i => t i/(∑i,t i)
    let r := fun j => s j/(∑j,s j)
    let x := ∑i,q i*cos (a i)
    let y := ∑i,q i*sin (a i)
    let u := ∑j,r j*cos (b j)
    let v := ∑j,r j*sin (b j)
    G*(1-(x*u+y*v))=(Fintype.card ι:ℝ)/(∑i,t i)+(Fintype.card κ:ℝ)/(∑j,s j)-
      ∑i,∑j,q i*r j*((t i)⁻¹+(s j)⁻¹-G*(1-cos (a i-b j))) := by
  let T := ∑i,t i
  let H := ∑j,s j
  let q := fun i => t i/T
  let r := fun j => s j/H
  have Tp : 0<T := sum_pos (fun i _ => tp i) univ_nonempty
  have Hp : 0<H := sum_pos (fun j _ => sp j) univ_nonempty
  have q1 : ∑i,q i=1 := by simp only [q,←sum_div]; exact div_self Tp.ne'
  have r1 : ∑j,r j=1 := by simp only [r,←sum_div]; exact div_self Hp.ne'
  have tc : (∑i,q i*(t i)⁻¹)=(Fintype.card ι:ℝ)/T := by
    simp_rw [show ∀i,q i*(t i)⁻¹=1/T by intro i; dsimp [q]; field_simp [(tp i).ne',Tp.ne']]
    simp only [sum_const,card_univ,nsmul_eq_mul,div_eq_mul_inv,one_mul]
  have sc : (∑j,r j*(s j)⁻¹)=(Fintype.card κ:ℝ)/H := by
    simp_rw [show ∀j,r j*(s j)⁻¹=1/H by intro j; dsimp [r]; field_simp [(sp j).ne',Hp.ne']]
    simp only [sum_const,card_univ,nsmul_eq_mul,div_eq_mul_inv,one_mul]
  have split (i j) : q i*r j*((t i)⁻¹+(s j)⁻¹-G*(1-cos (a i-b j))) =
      (q i*(t i)⁻¹)*r j+q i*(r j*(s j)⁻¹)-
      G*(q i*r j-(q i*cos (a i))*(r j*cos (b j))-(q i*sin (a i))*(r j*sin (b j))) := by
    rw [Real.cos_sub]
    ring
  change G*(1-((∑i,q i*cos (a i))*(∑j,r j*cos (b j))+
    (∑i,q i*sin (a i))*(∑j,r j*sin (b j))))=(Fintype.card ι:ℝ)/T+(Fintype.card κ:ℝ)/H-
      ∑i,∑j,q i*r j*((t i)⁻¹+(s j)⁻¹-G*(1-cos (a i-b j)))
  simp_rw [split,mul_sub,sum_sub_distrib,sum_add_distrib,←mul_sum,←sum_mul]
  simp only [q1,r1,tc,sc,one_mul,mul_one]
  ring

/-- Original positive leverage weights preserve a uniform fraction of
nonnegative cross slack. This gives the loss term after averaging. -/
theorem cross_slack_weighted_lower {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (q : ι→ℝ) (r : κ→ℝ) (W : ι→κ→ℝ)
    (s : ℝ) (s0 : 0≤s) (qL : ∀i,s/(Fintype.card ι:ℝ)≤q i)
    (rL : ∀j,s/(Fintype.card κ:ℝ)≤r j) (W0 : ∀i j,0≤W i j) :
    s^2*(∑i,∑j,W i j)/((Fintype.card ι:ℝ)*(Fintype.card κ:ℝ))≤∑i,∑j,q i*r j*W i j := by
  have iP : 0<(Fintype.card ι:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have jP : 0<(Fintype.card κ:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have each (i j) : (s/(Fintype.card ι:ℝ))*(s/(Fintype.card κ:ℝ))*W i j≤q i*r j*W i j :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul (qL i) (rL j) (div_nonneg s0 jP.le) ((div_nonneg s0 iP.le).trans (qL i))) (W0 i j)
  have full := sum_le_sum (s:=univ) (fun i (_ : i∈univ) =>
    sum_le_sum (s:=univ) (fun j (_ : j∈univ) => each i j))
  simp_rw [←mul_sum] at full
  convert full using 1
  field_simp [iP.ne',jP.ne'] <;> ring

#print axioms leverage_weighted_cross_identity
#print axioms cross_slack_weighted_lower
end
end VolumePaper.PairEnd
