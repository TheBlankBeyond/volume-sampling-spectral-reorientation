import VolumePaper.MultiEndGaussianLowerTail

namespace VolumePaper.MultiEnd
open Real Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

private theorem radius_rate {r s : ℝ} (rp : 0<r) (sp : 0<s) :
    (s-r)^2≤r^2*((s/r)^2-1-log ((s/r)^2)) := by
  rw [Real.log_pow]
  have lg := Real.log_le_sub_one_of_pos (div_pos sp rp)
  have scale := mul_le_mul_of_nonneg_left lg (sq_nonneg r)
  have eq : r^2*(s/r-1)=r*s-r^2 := by field_simp
  rw [eq] at scale
  have e : r^2*(s/r)^2=s^2 := by field_simp
  nlinarith only [scale,e]

/-- One-sided radius probabilities for a true standard Gaussian vector,
with both signs and a dimension-free additive threshold. -/
theorem gaussian_radius_band (d : ℕ) {c : ℝ} (cp : 0<c) :
    let μ := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
    let R (x : Fin d→ℝ) := Real.sqrt (∑i,x i^2)
    1-exp (-(c^2)/2)≤μ.real {x | Real.sqrt d-c≤R x} ∧
    1-exp (-(c^2)/2)≤μ.real {x | R x≤Real.sqrt d+c} := by
  classical
  let μ := Measure.pi (fun _ : Fin d => gaussianReal 0 1)
  let R (x : Fin d→ℝ) := Real.sqrt (∑i,x i^2)
  have ms : Measurable R := by dsimp only [R]; fun_prop
  let r := Real.sqrt d
  have rn : 0≤r := Real.sqrt_nonneg _
  have rs : r^2=d := Real.sq_sqrt (Nat.cast_nonneg d)
  have sums x : (R x)^2=∑i,x i^2 := Real.sq_sqrt (sum_nonneg (fun i _ => sq_nonneg (x i)))
  have nn x : 0≤R x := Real.sqrt_nonneg _
  have ep : 0≤exp (-(c^2)/2) := (Real.exp_pos _).le
  change 1-exp (-(c^2)/2)≤μ.real {x | r-c≤R x} ∧ 1-exp (-(c^2)/2)≤μ.real {x | R x≤r+c}
  by_cases pos : 0<d
  · have rp : 0<r := Real.sqrt_pos.mpr (by exact_mod_cast pos)
    constructor
    · by_cases room : 0<r-c
      · let z := (r-c)/r
        have zp : 0<z := div_pos room rp
        have small : z<1 := (div_lt_one rp).mpr (by linarith)
        have rate := radius_rate rp room
        change ((r-c)-r)^2≤r^2*(z^2-1-log (z^2)) at rate
        rw [rs] at rate
        have up := chi_square_lower (sq_pos_of_pos zp) (by nlinarith only [mul_pos (sub_pos.mpr small) (show 0<1+z by positivity)]) d
        have eq : z^2*(d:ℝ)=(r-c)^2 := by rw [←rs]; dsimp only [z]; field_simp
        have subset : {x | R x<r-c}⊆{x | (∑i,x i^2)≤z^2*(d:ℝ)} := fun x hx => by
          change (∑i,x i^2)≤z^2*d
          rw [eq,←sums]
          exact pow_le_pow_left₀ (nn x) (le_of_lt hx) 2
        have fail : μ.real {x|R x<r-c}≤exp (-(c^2)/2) :=
          (measureReal_mono subset).trans (up.trans (Real.exp_le_exp.mpr (by nlinarith only [rate])))
        have comp := measureReal_compl (μ:=μ) (measurableSet_le measurable_const ms : MeasurableSet {x | r-c≤R x})
        have neg : {x | r-c≤R x}ᶜ={x | R x<r-c} := by
          ext x
          change (¬r-c≤R x) ↔ R x<r-c
          exact not_le
        rw [neg,probReal_univ] at comp
        linarith only [comp,fail]
      · have all : {x | r-c≤R x}=Set.univ := Set.eq_univ_of_forall (fun x => (le_of_not_gt room).trans (nn x))
        rw [all,probReal_univ]
        linarith only [ep]
    · let z := (r+c)/r
      have big : 1<z := (one_lt_div rp).mpr (by linarith)
      have rate := radius_rate rp (show 0<r+c by positivity)
      change ((r+c)-r)^2≤r^2*(z^2-1-log (z^2)) at rate
      rw [rs] at rate
      have up := chi_square_upper (show 1<z^2 by nlinarith only [mul_pos (sub_pos.mpr big) (by linarith only [big] : 0<1+z)]) d
      have eq : z^2*(d:ℝ)=(r+c)^2 := by rw [←rs]; dsimp only [z]; field_simp
      have sub : {x | r+c<R x}⊆{x | z^2*(d:ℝ)≤∑i,x i^2} := fun x hx => by
        change z^2*d≤∑i,x i^2
        rw [eq,←sums]
        exact pow_le_pow_left₀ (by positivity) (le_of_lt hx) 2
      have fail : μ.real {x|r+c<R x}≤exp (-(c^2)/2) :=
        (measureReal_mono sub).trans (up.trans (Real.exp_le_exp.mpr (by nlinarith only [rate])))
      have comp := measureReal_compl (μ:=μ) (measurableSet_le ms measurable_const : MeasurableSet {x | R x≤r+c})
      have neg : {x | R x≤r+c}ᶜ={x | r+c<R x} := by ext; simp
      rw [neg,probReal_univ] at comp
      linarith only [comp,fail]
  · have dz : d=0 := by omega
    subst d
    simp [R,r,cp.le,show -c≤0 by linarith,μ,ep]

#print axioms gaussian_radius_band
end VolumePaper.MultiEnd

