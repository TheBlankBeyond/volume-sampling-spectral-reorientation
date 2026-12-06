import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace VolumePlanarDesign

/-- Every barycenter of three points on the real unit circle is within
Euclidean distance one of one of those three points. This is the rounding
lemma used for both lattice-triangle orientations. -/
theorem round_triangle (a b c x y x₁ y₁ x₂ y₂ x₃ y₃ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a + b + c = 1)
    (hx : a*x₁+b*x₂+c*x₃=x) (hy : a*y₁+b*y₂+c*y₃=y)
    (h₁ : x₁^2+y₁^2=1) (h₂ : x₂^2+y₂^2=1) (h₃ : x₃^2+y₃^2=1) :
    (x-x₁)^2+(y-y₁)^2 ≤ 1 ∨ (x-x₂)^2+(y-y₂)^2 ≤ 1 ∨
    (x-x₃)^2+(y-y₃)^2 ≤ 1 := by
  by_contra! h
  obtain ⟨hA,hB,hC⟩ := h
  let q₁ := (x-x₁)^2+(y-y₁)^2-1
  let q₂ := (x-x₂)^2+(y-y₂)^2-1
  let q₃ := (x-x₃)^2+(y-y₃)^2-1
  have hp₁ : 0 < q₁ := by dsimp [q₁]; linarith
  have hp₂ : 0 < q₂ := by dsimp [q₂]; linarith
  have hp₃ : 0 < q₃ := by dsimp [q₃]; linarith
  have hn₁ := mul_nonneg ha hp₁.le
  have hn₂ := mul_nonneg hb hp₂.le
  have hn₃ := mul_nonneg hc hp₃.le
  have hpos : 0 < a*q₁+b*q₂+c*q₃ := by
    rcases lt_or_eq_of_le ha with h | h
    · linarith only [mul_pos h hp₁, hn₂, hn₃]
    rcases lt_or_eq_of_le hb with hh | hh
    · linarith only [hn₁, mul_pos hh hp₂, hn₃]
    have : 0 < c := by linarith
    linarith only [hn₁, hn₂, mul_pos this hp₃]
  have identity : a*q₁+b*q₂+c*q₃ = -x^2-y^2 := by
    dsimp [q₁,q₂,q₃]
    linear_combination (x^2+y^2)*hs - 2*x*hx - 2*y*hy + a*h₁+b*h₂+c*h₃
  nlinarith only [hpos,identity,sq_nonneg x,sq_nonneg y]

/-- Scalar exterior-edge estimate, including a negative target displacement
for large regularization. The left side is the squared normal rounding cost
after subtracting the chord correction. -/
theorem exterior_chord (k h a s : ℝ) (hk : 1 ≤ k) (hs : 0 ≤ s)
    (hs' : s ≤ 1) (h₀ : h^2 ≤ a^2) (h₁ : (k-h)^2-1 = a^2) :
    (k*s-h)^2-s^2 ≤ a^2 := by
  have hn : 0 ≤ k^2-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ k+1 by linarith)]
  have hcorr := mul_nonneg hn (mul_nonneg hs (sub_nonneg.mpr hs'))
  have hlow := mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr h₀)
  nlinarith only [hcorr,hlow,congrArg (fun q : ℝ => s*q) h₁]

/-- Exact integer obstruction for the three directions in the even-k lower
witness. The second term is the squared vertical displacement, with the
trigonometric square already evaluated. -/
theorem even_witness (m h₀ h₁ h₂ : ℕ) (hm : 0 < m) (hc : h₀+h₁+h₂=2*m) :
    1 ≤ ((1+1/(2*(m:ℝ)))*(h₀:ℝ)-1)^2
        +(1-(1/(2*(m:ℝ)))^2)*((h₁:ℝ)-(h₂:ℝ))^2 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : (0:ℝ) < 2*m := by linarith
  have hz : 0 < 1/(2*(m:ℝ)) := by positivity
  have hz' : 1/(2*(m:ℝ)) ≤ 1 := (div_le_iff₀ hmp).2 (by linarith)
  have hf : 0 ≤ 1-(1/(2*(m:ℝ)))^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz') (show 0 ≤ 1+1/(2*(m:ℝ)) by linarith)]
  have hs := mul_nonneg hf (sq_nonneg ((h₁:ℝ)-(h₂:ℝ)))
  by_cases z : h₀=0
  · subst h₀; simpa using hs
  by_cases o : h₀=1
  · subst h₀
    have hne : h₁ ≠ h₂ := by omega
    have hdiff : 1 ≤ ((h₁:ℝ)-(h₂:ℝ))^2 := by
      rcases lt_or_gt_of_ne hne with h | h
      · have hu : (h₁:ℝ)+1 ≤ h₂ := by exact_mod_cast h
        nlinarith only [mul_nonneg (show 0 ≤ (h₂:ℝ)-h₁-1 by linarith)
                                     (show 0 ≤ (h₂:ℝ)-h₁+1 by linarith)]
      · have hu : (h₂:ℝ)+1 ≤ h₁ := by exact_mod_cast h
        nlinarith only [mul_nonneg (show 0 ≤ (h₁:ℝ)-h₂-1 by linarith)
                                     (show 0 ≤ (h₁:ℝ)-h₂+1 by linarith)]
    have hgain := mul_le_mul_of_nonneg_left hdiff hf
    push_cast
    nlinarith only [hgain]
  have ht : (2:ℝ) ≤ h₀ := by exact_mod_cast (show 2 ≤ h₀ by omega)
  have hu : 1 ≤ (1+1/(2*(m:ℝ)))*(h₀:ℝ)-1 := by
    nlinarith only [mul_nonneg hz.le (show 0 ≤ (h₀:ℝ) by positivity),ht]
  nlinarith only [hs,mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ (1+1/(2*(m:ℝ)))*(h₀:ℝ)-1+1 by linarith)]

/-- Scalar projection inequality when the polygon's nearest point is a
vertex, the branch specific to large (finite) scalar regularization. -/
theorem exterior_vertex (k h a q w : ℝ) (hk : 1 ≤ k) (hh : h < -k)
    (hq : q ≤ 1) (hv : k+h*q ≤ (k+h)*w) (ha : (k-h)^2-1=a^2) :
    k^2-1-2*k*h*w+(h^2-a^2)*q ≤ 0 := by
  have hk0 : 0 < k := by linarith
  have hh0 : h < 0 := by linarith
  have hn : 0 ≤ k^2-1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (show 0 ≤ k+1 by linarith)]
  have hc : (k^2+1)*h-k*(k^2-1) ≤ 0 :=
    sub_nonpos.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hh0.le)
      (mul_nonneg hk0.le hn))
  have hlin := mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.mpr hq)
  have hsign : 2*k*h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hh0.le
  have hrem := mul_nonpos_of_nonpos_of_nonneg hsign (sub_nonneg.mpr hv)
  have hz : 0 < -(k+h) := by linarith
  by_contra! hbad
  have hzero := congrArg (fun z : ℝ => (k+h)*q*z) ha
  nlinarith only [hlin,hrem,hzero,mul_pos hz hbad]

#print axioms exterior_vertex
#print axioms round_triangle
#print axioms exterior_chord
#print axioms even_witness
end VolumePlanarDesign
