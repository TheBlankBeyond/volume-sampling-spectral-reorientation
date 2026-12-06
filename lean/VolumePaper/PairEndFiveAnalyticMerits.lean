import VolumePaper.PairEndFiveAnalyticTargets
import VolumePaper.PairEndDirectPointPhysical

namespace VolumePaper.PairEnd.FiveSpectral
open Finset VolumePaper.Model
open scoped BigOperators
noncomputable section

def prefixValue (b h a : ℝ) := 1-a+3*b*a/(b+a*(1+h))

theorem prefix_concave_box {b h a L U : ℝ} (bp : 0<b) (h0 : 0≤h)
    (L0 : 0≤L) (La : L≤a) (aU : a≤U) :
    min (prefixValue b h L) (prefixValue b h U)≤prefixValue b h a := by
  have a0 := L0.trans La
  have U0 := a0.trans aU
  rcases eq_or_lt_of_le (La.trans aU) with e|less
  · have equal : a=L := le_antisymm (aU.trans e.ge) La
    simp [equal,e.symm]
  let T := (a-L)/(U-L)
  have tp : 0≤T := div_nonneg (sub_nonneg.mpr La) (sub_nonneg.mpr less.le)
  have tq : T≤1 := (div_le_one (sub_pos.mpr less)).mpr (by linarith only [aU])
  let R := fun a => prefixValue b h a
  have pos (x : ℝ) (xp : 0≤x) : 0<b+x*(1+h) := by positivity
  have alg :
      R a-((1-T)*R L+T*R U)=
      3*b^2*(1+h)*(a-L)*(U-a)/((b+a*(1+h))*(b+L*(1+h))*(b+U*(1+h))) := by
    dsimp [R,T,prefixValue]
    field_simp [(sub_pos.mpr less).ne',(pos _ a0).ne',(pos _ L0).ne',(pos _ U0).ne']
    <;> ring
  have mid : (1-T)*R L+T*R U≤R a := by
    apply sub_nonneg.mp
    rw [alg]
    positivity
  apply le_trans _ mid
  change min (R L) (R U) ≤ (1-T)*R L+T*R U
  have s := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (R L) (R U)) (sub_nonneg.mpr tq))
    (mul_le_mul_of_nonneg_left (min_le_right (R L) (R U)) tp)
  linarith only [s]

theorem prefix_heads_monotone {a b c h H : ℝ} (ap : 0≤a) (bp : 0<b) (bc : b≤c)
    (h0 : 0≤h) (hh : h≤H) : prefixValue b H a≤prefixValue c h a := by
  unfold prefixValue
  have cp := bp.trans_le bc
  have pos : 0<b+a*(1+H) := by have : 0≤H := h0.trans hh; positivity
  have pos' : 0<c+a*(1+h) := by positivity
  apply add_le_add_right
  apply (div_le_div_iff₀ pos pos').mpr
  have one := mul_nonneg (sub_nonneg.mpr bc) (show 0≤a^2*(1+h) by positivity)
  have two := mul_nonneg (sub_nonneg.mpr hh) (show 0≤a^2*c by positivity)
  nlinarith only [one,two]

/-- The strongest prefix certificate used at any of the five-row
compact boxes. Its scalar endpoint minima are taken before comparing
to the physical mean. -/
theorem physical_prefix_box (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : v 2+v 3+v 4=1) {b H L U : ℝ} (bp : 0<b) (bc : b≤v 1)
    (hh : v 1/v 0≤H) (L0 : 0≤L) (La : L≤v 2) (aU : v 2≤U) :
    min (prefixValue b H L) (prefixValue b H U)≤x v 2 := by
  have h0 : 0≤v 1/v 0 := div_nonneg (vp _).le (vp _).le
  have m : ∑j : Fin 3,DirectCover.spectralTail (m:=1) v j=1 := by
    rw [Fin.sum_univ_three]
    exact mass
  have h := (DirectCover.normalized_spectrum_lower_merits (m:=1) v vp ord m).prefixLower
  change prefixValue (v 1) (v 1/v 0) (v 2)≤x v 2 at h
  exact (prefix_concave_box bp (h0.trans hh) L0 La aU).trans
    ((prefix_heads_monotone (vp _).le bp bc h0 hh).trans h)

#print axioms physical_prefix_box
end
end VolumePaper.PairEnd.FiveSpectral
