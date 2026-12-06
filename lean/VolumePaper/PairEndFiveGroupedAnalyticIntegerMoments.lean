import VolumePaper.PairEndFiveGroupedAnalyticIntegerTarget
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace VolumePaper.PairEnd.FiveGroupedAnalytic.IntegerTarget
open Raw

def xq (B : Box) (t : Bool) : ℚ :=
  let f := if t then q B.f.lo else 0
  max (max (max (q B.a.lo) f) (max (q B.j.lo) f)) (1/3)
def jq (B : Box) (t : Bool) : ℚ :=
  let f := if t then q B.f.lo else 0
  max (max (q B.j.lo) f) ((1-xq B t)/2)

theorem x3_cast (B : Box) (t : Bool) : (x3 B t:ℚ)/(3*S)=xq B t := by
  have pos : (0:ℚ)≤3*S := by norm_num [S]
  have q3 (k : ℤ) : ((3*k:ℤ):ℚ)/(3*S)=q k := by simp [q,S];ring
  have ff : (f3 B t:ℚ)/(3*S)=(if t then q B.f.lo else 0) := by
    cases t <;> simp [f3,q,S] <;> ring
  unfold x3 xq
  simp only [Int.cast_max,←max_div_div_right pos,q3,ff]
  norm_num [S]

theorem x_cast (B : Box) (t : Bool) : (X B t:ℚ)/D=xq B t := by
  rw [←x3_cast]
  simp [X,D,S]
  ring

theorem j_cast (B : Box) (t : Bool) : (J B t:ℚ)/D=jq B t := by
  have pos : (0:ℚ)≤D := by norm_num [D,S]
  have q6 (k : ℤ) : ((6*k:ℤ):ℚ)/D=q k := by simp [q,D,S];ring
  have ff : ((2*f3 B t:ℤ):ℚ)/D=(if t then q B.f.lo else 0) := by
    cases t <;> simp [f3,D,q,S] <;> ring
  have tail : (((3*S-x3 B t:ℤ):ℚ)/D)=(1-xq B t)/2 := by
    rw [←x3_cast];simp [D,S];ring
  unfold J jq
  simp only [Int.cast_max,←max_div_div_right pos,q6,ff,tail]

theorem r_cast (B : Box) (t : Bool) : (R B t:ℚ)/D=1-xq B t-jq B t := by
  rw [←x_cast,←j_cast];simp [R,sub_div,D,S]

theorem moments_cast (B : Box) (t : Bool) :
    momentsRat B t=((U B t:ℚ)/(D:ℚ)^2,(V B t:ℚ)/(D:ℚ)^3) := by
  change (xq B t*jq B t+xq B t*(1-xq B t-jq B t)+jq B t*(1-xq B t-jq B t),
    xq B t*jq B t*(1-xq B t-jq B t))=_
  rw [←r_cast,←x_cast,←j_cast]
  simp only [U,V,Int.cast_add,Int.cast_mul]
  apply Prod.ext <;> dsimp <;> ring

theorem low_cast (B : Box) (t : Bool) : lowerMomentRat B t=(low B t:ℚ)/DL := by
  let i := B.a.hi
  let j := B.j.hi
  let f := if t then B.f.hi else j
  have ff : (if t then q B.f.hi else q j)=q f := by cases t <;> rfl
  have dp : (0:ℚ)≤DL := by norm_num [DL,S]
  have a : ((((S-i)*S:ℤ):ℚ)/DL)=(1-q i)/2 := by simp [DL,S,q];ring
  have b : (((S^2-i^2-j^2-f*(S-B.a.lo-B.j.lo):ℤ):ℚ)/DL)=
      (1-q i^2-q j^2-q f*(1-q B.a.lo-q B.j.lo))/2 := by simp [DL,S,q];ring
  change max (max 0 ((1-q i)/2))
    ((1-q i^2-q j^2-(if t then q B.f.hi else q j)*(1-q B.a.lo-q B.j.lo))/2)=
    ((max (max 0 ((S-i)*S)) (S^2-i^2-j^2-f*(S-B.a.lo-B.j.lo)):ℤ):ℚ)/DL
  simp only [Int.cast_max,←max_div_div_right dp,Int.cast_zero,zero_div,ff,a,b]

end VolumePaper.PairEnd.FiveGroupedAnalytic.IntegerTarget


