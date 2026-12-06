import VolumePaper.PairEndFiveGroupedAnalyticIntegerMoments
import VolumePaper.PairEndFiveGroupedAnalyticIntegerRatios
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace VolumePaper.PairEnd.FiveGroupedAnalytic.IntegerTarget
open Raw

private theorem compare_with_unit (m n k a b : ℚ) (hn : 0<n) (hb : 0<b)
    (le : m*a*S≤n*k*b) : m/n*(a/b)≤k/S := by
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hn hb) (by norm_num [S])]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using le

/-- Integer cross-products for the absolute and relative five-row moment caps. -/
theorem capCheck_sound (B : Box) (third : Bool) (m n K : ℤ)
    (ok : capCheck B third m n K=true) :
    targetCheck B third ((m:ℚ)/n) K=true := by
  let c := 6*B.b.hi
  let h := 6*B.h.lo
  let u := U B third
  let v := V B third
  let l := low B third
  let an := c*(c*D+u)*D+h*(c*u+v)
  let ad := D*(c*(c+D)*D+h*(c*D+u))
  let ln := h*(c*DL+l*D)
  let ld := c*DL*(D+c)
  let rn := (c*D+u)*(3*ld+2*ln)
  let rd := D*(D+c)*(ld+ln)
  change decide (0<c ∧ 0≤h ∧ 0≤u ∧ 0≤m ∧ 0<n ∧
    (m*(3*an)*S≤n*K*ad ∨ m*rn*S≤n*K*rd))=true at ok
  rcases of_decide_eq_true ok with ⟨hc,hh,hu,hm,hn,hcases⟩
  have hp : (0:ℤ)≤l := le_trans (le_max_left ..) (le_max_left ..)
  have dc : (0:ℚ)<D := by norm_num [D,S]
  have dl : (0:ℚ)<DL := by norm_num [DL,S]
  have cp : (0:ℚ)<c := by exact_mod_cast hc
  have hz : (0:ℚ)≤h := by exact_mod_cast hh
  have uz : (0:ℚ)≤u := by exact_mod_cast hu
  have lz : (0:ℚ)≤l := by exact_mod_cast hp
  have mz : (0:ℚ)≤m := by exact_mod_cast hm
  have np : (0:ℚ)<n := by exact_mod_cast hn
  have coef : (0:ℚ)≤(m:ℚ)/n := by positivity
  have cq : q B.b.hi=(c:ℚ)/D := by simp [q,c,D,S];ring
  have hq : q B.h.lo=(h:ℚ)/D := by simp [q,h,D,S];ring
  have ep (B' : Box) (t : Bool) : (momentsRat B' t).1=(U B' t:ℚ)/(D:ℚ)^2 :=
    congrArg Prod.fst (moments_cast B' t)
  change decide (_≤q K)=true
  apply decide_eq_true
  rcases hcases with lc|rc
  · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) coef).trans
    have absolute : absoluteMeanRat B third=(3*(an:ℚ))/(ad:ℚ) := by
      unfold absoluteMeanRat
      rw [moments_cast,cq,hq]
      dsimp only
      push_cast [an,ad]
      exact absolute_ratio c h u v D cp hz uz dc
    rw [absolute]
    have adp : (0:ℚ)<ad := by dsimp [ad];push_cast;positivity
    apply compare_with_unit _ _ _ _ _ np adp
    exact_mod_cast lc
  · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) coef).trans
    have relative : relativeMeanRat B third=(rn:ℚ)/(rd:ℚ) := by
      unfold relativeMeanRat
      rw [low_cast,ep,cq,hq]
      push_cast [rn,rd,ln,ld]
      exact relative_ratio c h u l D DL cp hz uz lz dc dl
    rw [relative]
    have rdp : (0:ℚ)<rd := by dsimp [rd,ln,ld];push_cast;positivity
    apply compare_with_unit _ _ _ _ _ np rdp
    exact_mod_cast rc

end VolumePaper.PairEnd.FiveGroupedAnalytic.IntegerTarget

