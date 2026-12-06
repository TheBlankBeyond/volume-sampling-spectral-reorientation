import VolumePaper.MultiEndCoefficientMaximum

namespace VolumePaper.MultiEnd
open Finset
open scoped BigOperators

private theorem compare_coefficients {g y c z : ℝ} (hg : 1<g) (hy : 1<y) (hz : 0≤z)
    (tangent : aspectEntropy y≤(1+z)^2*aspectEntropy g)
    (load : (1-g⁻¹)*(1+z)<c*(1-y⁻¹)) :
    aspectCoefficient g<c*aspectCoefficient y := by
  let G := aspectEntropy g
  let Y := aspectEntropy y
  have gp : 0<G := (entropy_floor hg).1.trans_le ((entropy_floor hg).2.1.trans (entropy_floor hg).2.2)
  have yp : 0<Y := (entropy_floor hy).1.trans_le ((entropy_floor hy).2.1.trans (entropy_floor hy).2.2)
  have sy : 0<Real.sqrt (27/(64*Y)) := Real.sqrt_pos.mpr (by positivity)
  have sq : 27/(64*G)≤(1+z)^2*(27/(64*Y)) := by
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    change Y≤(1+z)^2*G at tangent
    nlinarith only [tangent]
  have rt : Real.sqrt (27/(64*G))≤(1+z)*Real.sqrt (27/(64*Y)) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    exact sq
  have h := mul_le_mul_of_nonneg_left rt (entropy_floor hg).1.le
  have hh := mul_lt_mul_of_pos_right load sy
  change (1-g⁻¹)*Real.sqrt (27/(64*G))<c*((1-y⁻¹)*Real.sqrt (27/(64*Y)))
  linarith only [h,hh]

/-- At every finite aspect X≥2, integer replication strictly improves the
universal coefficient. The integer and its admissibility are constructed. -/
theorem finite_aspect_strictly_improves {X : ℝ} (hx : 2≤X) :
    ∃h : ℕ,1≤h ∧ (h:ℝ)<X ∧ universalCoefficient <
      X/(X-1)*aspectCoefficient (X/h) := by
  classical
  obtain ⟨g,hg,maximum,best,station⟩ := aspect_maximizer
  have xp : 0<X := by linarith
  have xp' : 0<X-1 := by linarith
  have gp : 0<g := by linarith
  have gp' : 0<g-1 := by linarith
  have logp : 0<Real.log (g/(g-1)) := Real.log_pos ((one_lt_div gp').mpr (by linarith))
  rw [←maximum]
  by_cases initial : X≤g
  · refine ⟨1,le_rfl,by norm_num; linarith,?_⟩
    simp only [Nat.cast_one,div_one]
    apply compare_coefficients (z:=0) hg (by linarith) le_rfl
    · have tangent := entropy_tangent (by linarith : 1<X) hg
      have neg := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr initial) logp.le
      linarith
    · have cancel : X/(X-1)*(1-X⁻¹)=1 := by field_simp
      rw [cancel]
      have := inv_pos.mpr gp
      linarith
  · let h := ⌊X/g⌋₊
    have base : 1≤X/g := (one_le_div gp).mpr (le_of_not_ge initial)
    have hn : 1≤h := Nat.le_floor (by simpa using base)
    have hp : (1:ℝ)≤h := by exact_mod_cast hn
    have hpos : 0<(h:ℝ) := by linarith
    have lo := Nat.floor_le (show 0≤X/g by positivity)
    have hi := Nat.lt_floor_add_one (X/g)
    change (h:ℝ)≤X/g at lo
    change X/g<(h:ℝ)+1 at hi
    have h1 := (le_div_iff₀ gp).mp lo
    have h2 := (div_lt_iff₀ gp).mp hi
    let u := X-g*h
    let z := u/((h:ℝ)*g*(g-1))
    have up : 0≤u := by dsimp [u]; linarith
    have ug : u<g := by dsimp [u]; linarith
    have zp : 0≤z := div_nonneg up (by positivity)
    have hxg : (h:ℝ)<X := by
      have hgg := mul_lt_mul_of_pos_right hg hpos
      linarith
    refine ⟨h,hn,hxg,?_⟩
    have yh : 1<X/(h:ℝ) := (one_lt_div hpos).mpr hxg
    apply compare_coefficients hg yh zp
    · have H := entropy_tangent yh hg
      have eq : Real.log (g/(g-1))=2*aspectEntropy g/(g*(g-1)) :=
        (eq_div_iff (mul_pos gp gp').ne').mpr (by linarith only [station])
      have slope : (X/(h:ℝ)-g)*Real.log (g/(g-1))=2*z*aspectEntropy g := by
        rw [eq]
        dsimp only [z,u]
        field_simp
      rw [slope] at H
      have ent := (entropy_floor hg).1.trans_le ((entropy_floor hg).2.1.trans (entropy_floor hg).2.2)
      nlinarith only [H,mul_nonneg (sq_nonneg z) ent.le]
    · have dif : X/(X-1)*(1-(X/(h:ℝ))⁻¹)-(1-g⁻¹)*(1+z) =
          ((h:ℝ)*g*(g-1)-u*(u-1))/((h:ℝ)*g^2*(X-1)) := by
        dsimp only [z,u]
        field_simp; ring
      have sp := mul_pos (sub_pos.mpr ug) (show 0<g+u-1 by linarith)
      have step := mul_le_mul_of_nonneg_right hp (mul_pos gp gp').le
      have pos : 0<(h:ℝ)*g*(g-1)-u*(u-1) := by nlinarith only [sp,step]
      exact sub_pos.mp (dif ▸ div_pos pos (by positivity))

/-- The only admissible integer at balanced aspect is one, and the
normalized expression has the exact logarithmic form of M4. -/
theorem balanced_coefficient : (2:ℝ)*aspectCoefficient 2 =
    3*Real.sqrt 3/(8*Real.sqrt (2*Real.log 2)) := by
  have ent : aspectEntropy 2=2*Real.log 2 := by norm_num [aspectEntropy]
  rw [aspectCoefficient,ent,Real.sqrt_div (by norm_num),Real.sqrt_mul (by norm_num : (0:ℝ)≤64),
    show (27:ℝ)=9*3 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ)≤9)]
  rw [show Real.sqrt 9=3 by rw [show (9:ℝ)=(3:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)],
      show Real.sqrt 64=8 by rw [show (64:ℝ)=(8:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]]
  norm_num
  ring

#print axioms balanced_coefficient
#print axioms finite_aspect_strictly_improves
end VolumePaper.MultiEnd
