import VolumePaper.PairEndFiniteCompactCover
import VolumePaper.PairEndDirectUpperRelative
import VolumePaper.PairEndFiniteFlatOrder

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
noncomputable section

theorem relative_encoding (B : Box) (x : Point) (bx : inside B x)
    (bmin : 100000000≤B.b0) (hmin : 0≤B.h0) (u t U : ℝ) (u0 : 0≤u)
    (uU : u≤U) (U1 : U≤1) (t0 : 0≤t) (q : Moments)
    (uLower : realUnit (bounds B).low≤u) (UUpper : U≤realUnit q.upper) (tUpper : t≤realUnit q.third) :
    let L := x.h*(1+u/x.b)/(1+x.b)
    let W := x.h*(x.b*u+t)/(x.b*(x.b+u))
    3*((x.b+U)/(1+x.b))*min ((1+2*L/3)/(1+L)) ((1+W)/(1+L))≤realUnit (relativeQuot B q) := by
  let uh := q.upper
  let V := q.third
  let l := (bounds B).low
  let L := x.h*(1+u/x.b)/(1+x.b)
  let W := x.h*(x.b*u+t)/(x.b*(x.b+u))
  let N := md B.h0 (S+rd l B.b1)
  let Ld := rd N (S+B.b1)
  let D := md B.b0 (B.b0+l)
  let X := mu B.h1 (mu B.b1 uh+V)
  let F := ru (S+updiv (2*Ld) 3) (S+Ld)
  let G := ru (S+ru X D) (S+Ld)
  let R := ru (B.b1+uh) (S+B.b1)
  change t≤realUnit V at tUpper
  have b0i : 0<B.b0 := by omega
  have b0 := realUnit_pos b0i
  have bb := enclosed_real bx.1
  have hh := enclosed_real bx.2.1
  have bp : 0<x.b := b0.trans_le bb.1
  have b1 : 0<realUnit B.b1 := bp.trans_le bb.2
  have b1i : 0<B.b1 := realUnit_pos_iff.mp b1
  have h0r : 0≤realUnit B.h0 := realUnit_nonneg hmin
  have hp : 0≤x.h := h0r.trans hh.1
  have h1p : 0≤realUnit B.h1 := hp.trans hh.2
  have uUpper := uU.trans UUpper
  have U0 := u0.trans uU
  have lo : 0≤l := by
    change 0≤max (max 0 _) _
    exact (le_max_left 0 _).trans (le_max_left _ _)
  have Sd : 0<S+B.b1 := by norm_num [S] at *; omega
  have divNonneg {p q : ℤ} (p0 : 0≤p) (q0 : 0≤q) : 0≤rd p q :=
    Int.ediv_nonneg (mul_nonneg p0 (by decide)) q0
  have N0 : 0≤N := rounded_mul_nonneg hmin (add_nonneg (by decide) (divNonneg lo b1i.le))
  have Ld0 : 0≤Ld := divNonneg N0 Sd.le
  have SL : 0<S+Ld := add_pos_of_pos_of_nonneg (by decide) Ld0
  have Dp : 0<D := by
    change 0<B.b0*(B.b0+l)/S
    suffices 1≤B.b0*(B.b0+l)/S by omega
    apply (Int.le_ediv_iff_mul_le (by decide : 0<S)).mpr
    have ab : (100000000:ℤ)≤B.b0+l := by omega
    have this := mul_le_mul bmin ab (by norm_num) b0i.le
    norm_num [S] at *
    omega
  have Lu : realUnit Ld≤L := by
    have u' : realUnit (rd l B.b1)≤u/x.b := by
      apply (rounded_ratio_lower b1i).trans
      exact (div_le_div_of_nonneg_right uLower b1.le).trans
        (div_le_div_of_nonneg_left u0 bp bb.2)
    have top : realUnit N≤x.h*(1+u/x.b) := by
      apply (rounded_product_lower B.h0 (S+rd l B.b1)).trans
      simp only [realUnit_add,realUnit_scale]
      exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl u') h0r).trans
        (mul_le_mul_of_nonneg_right hh.1 (by positivity))
    apply (rounded_ratio_lower Sd).trans
    rw [realUnit_add,realUnit_scale]
    exact (div_le_div_of_nonneg_right top (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add le_rfl bb.2))
  have Wu : W≤realUnit (ru X D) := by
    have above : x.h*(x.b*u+t)≤realUnit X := by
      have uc := (mul_le_mul bb.2 uUpper u0 b1.le).trans (rounded_product_upper B.b1 uh)
      have tt := add_le_add uc tUpper
      apply (mul_le_mul_of_nonneg_left tt hp).trans
      apply (mul_le_mul_of_nonneg_right hh.2 ((by positivity : 0≤x.b*u+t).trans tt)).trans
      simpa only [realUnit_add] using rounded_product_upper B.h1 (mu B.b1 uh+V)
    have below : realUnit D≤x.b*(x.b+u) := by
      apply (rounded_product_lower B.b0 (B.b0+l)).trans
      simp only [realUnit_add]
      exact mul_le_mul bb.1 (add_le_add bb.1 uLower)
        (add_nonneg b0.le (realUnit_nonneg lo)) bp.le
    refine le_trans ?_ (rounded_ratio_upper Dp)
    exact (div_le_div_of_nonneg_left (by positivity) (realUnit_pos Dp) below).trans
      (div_le_div_of_nonneg_right above (realUnit_pos Dp).le)
  have L0 : 0≤L := by positivity
  have Ldu : 0≤realUnit Ld := realUnit_nonneg Ld0
  have Fu : (1+2*L/3)/(1+L)≤realUnit F := by
    apply le_trans _ (rounded_ratio_upper SL)
    simp only [realUnit_add,realUnit_scale]
    have step : (1+2*L/3)/(1+L)≤(1+2*realUnit Ld/3)/(1+realUnit Ld) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [Lu]
    apply step.trans
    have r := rounded_divisor_upper (2*Ld) (y:=3) (by decide)
    have e : realUnit (2*Ld)=2*realUnit Ld := by unfold realUnit; push_cast; ring
    rw [e] at r
    exact div_le_div_of_nonneg_right (add_le_add le_rfl r) (by positivity)
  have Gu : (1+W)/(1+L)≤realUnit G := by
    apply le_trans _ (rounded_ratio_upper SL)
    simp only [realUnit_add,realUnit_scale]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add le_rfl Lu)).trans
      (div_le_div_of_nonneg_right (add_le_add le_rfl Wu) (by positivity))
  have Ru : (x.b+U)/(1+x.b)≤realUnit R := by
    apply le_trans _ (rounded_ratio_upper Sd)
    simp only [realUnit_add,realUnit_scale]
    calc
      _ ≤ (realUnit B.b1+U)/(1+realUnit B.b1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [mul_nonneg (sub_nonneg.mpr bb.2) (sub_nonneg.mpr U1)]
      _ ≤ _ := div_le_div_of_nonneg_right (add_le_add le_rfl UUpper) (by positivity)
  have e : realUnit (3*R)=3*realUnit R := by unfold realUnit; push_cast; ring
  have r0 : 0≤realUnit R := (div_nonneg (by positivity) (by positivity)).trans Ru
  have productBound : 3*((x.b+U)/(1+x.b))*min ((1+2*L/3)/(1+L)) ((1+W)/(1+L))≤
      realUnit (mu (3*R) (min F G)) := by
    apply le_trans _ (rounded_product_upper (3*R) (min F G))
    rw [e,realUnit_min]
    exact mul_le_mul (mul_le_mul_of_nonneg_left Ru (by norm_num)) (min_le_min Fu Gu)
      (le_min (by positivity) (by positivity)) (mul_nonneg (by norm_num) r0)
  exact productBound

theorem absolute_encoding (B : Box) (x : Point) (bx : inside B x)
    (bp : 0<x.b) (h0 : 0≤B.h0) (U V : ℝ) (u0 : 0≤U) (u1 : U≤1)
    (v0 : 0≤V) (vv : V≤U^2) (q : Moments)
    (lowU : realUnit q.lower≤U) (upU : U≤realUnit q.upper) (upV : V≤realUnit q.third)
    (dp : 0<md B.b1 (B.b1+S)+md B.h0 (B.b1+q.lower)) :
    finiteQuot x.b x.h U V≤realUnit (absoluteQuot B q) := by
  let b := realUnit B.b1
  let h := realUnit B.h0
  let Nu := mu B.b1 (B.b1+q.upper)+mu B.h0 (mu B.b1 q.upper+q.third)
  let De := md B.b1 (B.b1+S)+md B.h0 (B.b1+q.lower)
  have b0 : 0<b := bp.trans_le (enclosed_real bx.1).2
  have h0' : 0≤h := realUnit_nonneg h0
  have top := finite_heads_monotone bp (enclosed_real bx.1).2 h0' (enclosed_real bx.2.1).1 u0 u1 v0 vv
  have upN : b*(b+U)+h*(b*U+V)≤realUnit Nu := by
    have bone := (mul_le_mul_of_nonneg_left (add_le_add le_rfl upU) b0.le).trans
      (by simpa only [realUnit_add] using rounded_product_upper B.b1 (B.b1+q.upper))
    have btwo := (mul_le_mul_of_nonneg_left
      (add_le_add ((mul_le_mul_of_nonneg_left upU b0.le).trans (rounded_product_upper B.b1 q.upper)) upV)
      h0').trans (by simpa only [realUnit_add] using rounded_product_upper B.h0 (mu B.b1 q.upper+q.third))
    simpa only [Nu,realUnit_add] using add_le_add bone btwo
  have lowD : realUnit De≤b*(b+1)+h*(b+U) := by
    have one := rounded_product_lower B.b1 (B.b1+S)
    have two := (rounded_product_lower B.h0 (B.b1+q.lower)).trans (by
      simp only [realUnit_add];exact mul_le_mul_of_nonneg_left (add_le_add le_rfl lowU) h0')
    simpa only [De,realUnit_add,realUnit_scale] using add_le_add one two
  apply top.trans
  apply le_trans _ (rounded_ratio_upper (show 0<De from dp))
  unfold finiteQuot
  have rn : 0≤b*(b+U)+h*(b*U+V) := by positivity
  exact (div_le_div_of_nonneg_left rn (realUnit_pos dp) lowD).trans
    (div_le_div_of_nonneg_right upN (realUnit_pos dp).le)

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact

