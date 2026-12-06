import VolumePaper.MultiEndSharpPopulationBounds

namespace VolumePaper.MultiEnd
open Real Finset
open scoped BigOperators

/-- The final retained prefix coefficient bounds one atom in every
subsequent cyclic pile. -/
theorem direct_remaining_atom {k t r : ℕ} {H S R A : ℝ} (H1 : 1≤H) (S1 : 1≤S) (RH : R≤H)
    (large : 202500*H^2≤k) (cut : k≤9*t) (rp : (r:ℝ)≤12101*H^2) (an : 0≤A)
    (qt : (k:ℝ)*A≤84*H/sqrt t+167*H*R/t) :
    (r:ℝ)*A≤41/1000*S := by
  have hp : 0<H := by linarith
  have kp : 0<(k:ℝ) := by nlinarith only [large,sq_pos_of_pos hp]
  have tk : (k:ℝ)≤9*t := by exact_mod_cast cut
  have tp : 0<(t:ℝ) := by linarith only [kp,tk]
  have root : 150*H≤sqrt (t:ℝ) := (Real.le_sqrt (by positivity) tp.le).mpr (by nlinarith only [large,tk])
  have first : 84*H/sqrt t≤84/150 := (div_le_iff₀ (sqrt_pos.mpr tp)).mpr (by linarith only [root])
  have second : 167*H*R/t≤167/22500 := (div_le_iff₀ tp).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left RH hp.le,large,tk])
  have qs : (k:ℝ)*A≤57/100 := by linarith only [qt,first,second]
  have rc : (r:ℝ)≤(12101/202500:ℝ)*k := by nlinarith only [large,rp]
  nlinarith only [mul_le_mul_of_nonneg_right rc an,qs,S1]

/-- Quantitative surplus of the diffuse protective frame over the
normalized physical budget at the final selected rank. -/
theorem direct_suffix_contradiction {r l h : ℕ} {H S : ℝ} (H1 : 1≤H) (S1 : 1≤S) (SH : S≤H)
    (lo : 12100*H^2≤r) (high : (r:ℝ)≤12101*H^2)
    (weak : (l:ℝ)≤(1+8*H)*S) (del : (h:ℝ)≤3*sqrt r+1) :
    let η := 133/1000*S/r
    let Z := ((9/10:ℝ)*r)*((r-l-h:ℕ)/((7/2:ℝ)*(l+h:ℕ)))
    0<h → H<min (8*H) (η*Z/(1+η*Z/(8*H))) := by
  let η := 133/1000*S/r
  let Z := ((9/10:ℝ)*r)*((r-l-h:ℕ)/((7/2:ℝ)*(l+h:ℕ)))
  change 0<h → H<min (8*H) (η*Z/(1+η*Z/(8*H)))
  intro hp
  have HP : 0<H := by linarith
  have sp : 0<S := by linarith
  have rp : 0<(r:ℝ) := by nlinarith only [lo,sq_pos_of_pos HP]
  have uz : sqrt (r:ℝ)≤111*H := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith only [high,sq_nonneg H]⟩
  have sh := le_mul_of_one_le_left sp.le H1
  have hl := le_mul_of_one_le_right HP.le S1
  have sum : (l:ℝ)+h≤343*H*S := by nlinarith only [weak,del,uz,H1,sh,hl]
  have hs2 := mul_le_mul_of_nonneg_left SH HP.le
  have lr : (l:ℝ)+h≤r := by nlinarith only [sum,lo,hs2,sq_nonneg H]
  have lrn : l+h≤r := by exact_mod_cast lr
  have ep : 0<(l:ℝ)+h := add_pos_of_nonneg_of_pos (Nat.cast_nonneg l) (by exact_mod_cast hp)
  have denom : 0<(7/2:ℝ)*((l:ℝ)+h) := by positivity
  have budget : 8/7*H<η*Z := by
    dsimp only [η,Z]
    rw [Nat.cast_sub (by omega : h≤r-l),Nat.cast_sub (by omega : l≤r),Nat.cast_add]
    rw [show 133/1000*S/(r:ℝ)*((9/10*r)*(((r:ℝ)-l-h)/(7/2*(l+h))))=
      (133/1000*S*(9/10)*((r:ℝ)-l-h))/(7/2*(l+h)) by field_simp]
    apply (lt_div_iff₀ denom).mpr
    have margin : 11757*H^2≤(r:ℝ)-l-h := by nlinarith only [lo,sum,hs2]
    have lower := mul_le_mul_of_nonneg_left margin sp.le
    have top := mul_le_mul_of_nonneg_left sum HP.le
    nlinarith only [lower,top,mul_pos sp (sq_pos_of_pos HP)]
  change H<min (8*H) (η*Z/(1+η*Z/(8*H)))
  apply lt_min (by linarith)
  have pos : 0<η*Z := (by positivity : 0<8/7*H).trans budget
  apply (lt_div_iff₀ (by positivity : 0<1+η*Z/(8*H))).mpr
  have cancel : H*(η*Z/(8*H))=η*Z/8 := by field_simp
  rw [mul_add,mul_one,cancel]
  linarith only [budget]

#print axioms direct_remaining_atom
#print axioms direct_suffix_contradiction
end VolumePaper.MultiEnd
