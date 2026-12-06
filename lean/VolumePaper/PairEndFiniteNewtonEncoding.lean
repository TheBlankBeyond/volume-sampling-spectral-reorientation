import VolumePaper.PairEndFiniteCompactArithmetic

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact

def newtonQuot (B : Box) (q : Moments) (l : ℤ) : ℤ :=
  let L := rd (md B.h0 (S+rd l B.b1)) (S+B.b1)
  mu (3*ru (B.b1+q.upper) (S+B.b1)) (ru (S+updiv (2*L) 3) (S+L))

noncomputable section

theorem newton_encoding (B : Box) (x : Point) (bx : inside B x)
    (bmin : 100000000≤B.b0) (hmin : 0≤B.h0) (u U : ℝ) (u0 : 0≤u)
    (uU : u≤U) (U1 : U≤1) (q : Moments) (l : ℤ) (lo : 0≤l)
    (uLower : realUnit l≤u) (UUpper : U≤realUnit q.upper) :
    let L := x.h*(1+u/x.b)/(1+x.b)
    3*((x.b+U)/(1+x.b))*((1+2*L/3)/(1+L))≤realUnit (newtonQuot B q l) := by
  let uh := q.upper
  let L := x.h*(1+u/x.b)/(1+x.b)
  let N := md B.h0 (S+rd l B.b1)
  let Ld := rd N (S+B.b1)
  let F := ru (S+updiv (2*Ld) 3) (S+Ld)
  let R := ru (B.b1+uh) (S+B.b1)
  have b0i : 0<B.b0 := by omega
  have b0 := realUnit_pos b0i
  have bb := enclosed_real bx.1
  have hh := enclosed_real bx.2.1
  have bp : 0<x.b := b0.trans_le bb.1
  have b1 : 0<realUnit B.b1 := bp.trans_le bb.2
  have b1i : 0<B.b1 := realUnit_pos_iff.mp b1
  have h0r : 0≤realUnit B.h0 := realUnit_nonneg hmin
  have hp : 0≤x.h := h0r.trans hh.1
  have U0 := u0.trans uU
  have Sd : 0<S+B.b1 := by norm_num [S] at *; omega
  have divNonneg {p q : ℤ} (p0 : 0≤p) (q0 : 0≤q) : 0≤rd p q :=
    Int.ediv_nonneg (mul_nonneg p0 (by decide)) q0
  have N0 : 0≤N := rounded_mul_nonneg hmin (add_nonneg (by decide) (divNonneg lo b1i.le))
  have Ld0 : 0≤Ld := divNonneg N0 Sd.le
  have SL : 0<S+Ld := add_pos_of_pos_of_nonneg (by decide) Ld0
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
  apply le_trans _ (rounded_product_upper (3*R) F)
  rw [e]
  exact mul_le_mul (mul_le_mul_of_nonneg_left Ru (by norm_num)) Fu
    (by positivity) (mul_nonneg (by norm_num) r0)

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
