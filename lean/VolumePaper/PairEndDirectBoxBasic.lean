import VolumePaper.PairEndDirectBoxCubic
import VolumePaper.PairEndDirectUpperAbsolute

namespace VolumePaper.PairEnd.DirectCover
noncomputable section

theorem unit_pos_iff_int_pos {z : ℤ} : 0<realUnit z ↔ 0<z := by
  exact realUnit_pos_iff

theorem signed_ratio_down {n d : ℤ} {N D : ℝ} (p : 0<D) (np : 0≤N)
    (num : realUnit n≤N) (den : D≤realUnit d) : realUnit (rd n d)≤N/D :=
  (rounded_ratio_lower (unit_pos_iff_int_pos.mp (p.trans_le den))).trans
    ((div_le_div_of_nonneg_right num (p.le.trans den)).trans (div_le_div_of_nonneg_left np p den))

theorem fixed_lower_nil {z : ℤ} (zp : 0≤z) : 0≤realUnit z := by
  simpa only [realUnit_zero] using realUnit_mono zp

theorem prefix_box_merit (B : Box) (x : Point) (domain : boxDomain B) (insideB : inside B x) :
    realUnit (S-B.a1+rd (3*md B.b0 B.a0) (B.b0+mu B.a0 (S+B.h1))) ≤
      1-x.a+3*x.b*x.a/(x.b+x.a*(1+x.h)) := by
  have b := enclosed_real insideB.1
  have h := enclosed_real insideB.2.1
  have a := enclosed_real insideB.2.2.1
  obtain ⟨bmin,_,hmin,_,amin,_,_,_⟩ := domain
  have bpos := realUnit_pos (by omega : 0<B.b0)
  have Bp := bpos.trans_le b.1
  have al := fixed_lower_nil amin
  have ap := al.trans a.1
  have hp := (fixed_lower_nil hmin).trans h.1
  let b₀ := realUnit B.b0
  let A₀ := realUnit B.a0
  let H := realUnit B.h1
  have den : 0<b₀+A₀*(1+H) := add_pos_of_pos_of_nonneg bpos (mul_nonneg al (by linarith only [h.2,hp]))
  have r := signed_ratio_down (n:=3*md B.b0 B.a0) (d:=B.b0+mu B.a0 (S+B.h1))
    den (N:=3*b₀*A₀) (by positivity)
    (by simp;dsimp only [b₀,A₀];linarith only [rounded_product_lower B.b0 B.a0])
    (by simp only [realUnit_add];dsimp [b₀,A₀,H];have t:=rounded_product_upper B.a0 (S+B.h1);simp at t;linarith)
  have d : 0<x.b+x.a*(1+x.h) := by positivity
  have mono : 3*b₀*A₀/(b₀+A₀*(1+H))≤3*x.b*x.a/(x.b+x.a*(1+x.h)) := by
    apply (div_le_div_iff₀ den d).mpr
    have g₁ := mul_nonneg (mul_nonneg bpos.le Bp.le) (sub_nonneg.mpr a.1)
    have g₂ := mul_nonneg (mul_nonneg al ap)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr b.1) (by linarith only [h.2,hp] : 0≤1+H))
        (mul_nonneg bpos.le (sub_nonneg.mpr h.2)))
    dsimp [b₀,A₀,H] at *
    nlinarith only [g₁,g₂]
  simp only [realUnit_add,realUnit_sub,realUnit_scale]
  linarith only [a.2,r.trans mono]

/-- Lower comparison of the integer tilted payoff and the true surrogate
payoff for either choice of its suffix moment (actual u, or diffuse U). -/
theorem tilted_payoff_box (b0 q temp : ℤ) (b Q u : ℝ)
    (bp : 0<realUnit b0) (bh : realUnit b0≤b) (qp : 0≤Q) (qlo : Q≤realUnit q)
    (up : realUnit temp≤u) (u1 : u≤1) :
    realUnit (2*rd (b0+md q temp) (b0+q))≤2*(b+Q*u)/(b+Q) := by
  let l := realUnit b0
  let t := realUnit q
  have tp := qp.trans qlo
  have p : 0<l+t := add_pos_of_pos_of_nonneg bp tp
  have p' : 0<b+Q := add_pos_of_pos_of_nonneg (bp.trans_le bh) qp
  have den : 0<realUnit (b0+q) := by simpa [l,t] using p
  have H := rounded_ratio_lower (x:=b0+md q temp) (unit_pos_iff_int_pos.mp den)
  rw [realUnit_add,realUnit_add] at H
  have n := (rounded_product_lower q temp).trans (mul_le_mul_of_nonneg_left up tp)
  have L := H.trans (div_le_div_of_nonneg_right (add_le_add_right n (realUnit b0)) p.le)
  have cmp : (l+t*u)/(l+t)≤(b+Q*u)/(b+Q) := by
    apply (div_le_div_iff₀ p p').mpr
    have g₁ := mul_nonneg (sub_nonneg.mpr bh) tp
    have g₂ := mul_nonneg bp.le (sub_nonneg.mpr qlo)
    nlinarith only [mul_nonneg (sub_nonneg.mpr u1) (add_nonneg g₁ g₂)]
  simp only [unit_int_multiple,Int.cast_ofNat]
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (L.trans cmp) (by norm_num)

end
end VolumePaper.PairEnd.DirectCover
