import VolumePaper.PairEndDirectBoxBasic

namespace VolumePaper.PairEnd.DirectCover
noncomputable section

theorem soules_box_merit (B : Box) (x : Point) (domain : boxDomain B) (inx : inside B x)
    (feas : feasible x) (hpos : 0≤x.h) (h1 : x.h≤1) (a1 : x.a≤1) :
    let h := B.h1
    let lo := B.b0
    let hi := B.b1
    let a := B.a1
    let ratio := rd (S+2*lo-mu a a) (mu (S+2*hi) (S+2*hi)-md B.a0 B.a0)
    realUnit (S+rd (lo-mu h a) (2*lo+h)+md (md (max 0 (lo-a)) ratio) (rd S (S+mu h (S+ru S lo)))) ≤
      1+(x.b-x.h*x.a)/(2*x.b+x.h)+(x.b-x.a)*
        ((1+2*x.b-x.a^2)/((1+2*x.b)^2-x.a^2))*(1/(1+x.h*(1+1/x.b))) := by
  obtain ⟨lb,_,_,_,la,_,_,_⟩ := domain
  obtain ⟨bl,bu⟩ := enclosed_real inx.1
  obtain ⟨hl,hu⟩ := enclosed_real inx.2.1
  obtain ⟨al,au⟩ := enclosed_real inx.2.2.1
  have lp := realUnit_pos (by omega : 0<B.b0)
  have bp := lp.trans_le bl
  have Hp := hpos.trans hu
  have al0 := fixed_lower_nil la
  have ap := al0.trans al
  have byu := bp.trans_le bu
  have aHi := ap.trans au
  have Ab := feas.1
  let l := realUnit B.b0
  let H := realUnit B.h1
  let T := realUnit B.a1
  let N := 1+2*x.b-x.a^2
  let D := (1+2*x.b)^2-x.a^2
  let R := N/D
  let rr := rd (S+2*B.b0-mu B.a1 B.a1) (mu (S+2*B.b1) (S+2*B.b1)-md B.a0 B.a0)
  have nx : 0≤N := by dsimp [N];nlinarith only [mul_nonneg (sub_nonneg.mpr a1) (by linarith : 0≤1+x.a),bp]
  have dx : 0<D := by dsimp [D];nlinarith only [mul_pos (by linarith : 0<1+2*x.b-x.a) (by linarith : 0<1+2*x.b+x.a)]
  have rn : 0≤R := div_nonneg nx dx.le
  have ratio : realUnit rr≤R := by
    apply signed_ratio_down dx nx
    · have P := rounded_product_upper B.a1 B.a1
      simp only [realUnit_sub,realUnit_add,realUnit_scale,unit_int_multiple,Int.cast_ofNat]
      dsimp [N]
      nlinarith only [P,mul_self_le_mul_self ap au,bl]
    · have P := rounded_product_upper (S+2*B.b1) (S+2*B.b1)
      simp at P
      have L := rounded_product_lower B.a0 B.a0
      simp only [realUnit_sub]
      dsimp [D]
      nlinarith only [P,L,mul_self_le_mul_self (by linarith : 0≤1+2*x.b)
        (by linarith only [bu] : 1+2*x.b≤1+2*realUnit B.b1),mul_self_le_mul_self al0 al]
  have f0 : 0<2*l+H := by linarith only [lp,Hp]
  have f1 : 0<2*x.b+x.h := by linarith only [bp,hpos]
  have den0 : realUnit (2*B.b0+B.h1)=2*l+H := by simp [l,H]
  have first := rounded_ratio_lower (x:=B.b0-mu B.h1 B.a1) (unit_pos_iff_int_pos.mp (den0 ▸ f0))
  rw [den0,realUnit_sub] at first
  have p := rounded_product_upper B.h1 B.a1
  have mf : realUnit (rd (B.b0-mu B.h1 B.a1) (2*B.b0+B.h1))≤(x.b-x.h*x.a)/(2*x.b+x.h) := by
    apply first.trans
    apply (le_trans (b:=(l-H*T)/(2*l+H)) _ _)
    · exact div_le_div_of_nonneg_right (sub_le_sub_left p _) f0.le
    · apply (div_le_div_iff₀ f0 f1).mpr
      have w := mul_le_mul bl hu hpos bp.le
      have w' := mul_le_mul w au ap (mul_nonneg bp.le Hp)
      dsimp only [l,H,T]
      nlinarith only [w,w',mul_nonneg (mul_nonneg hpos Hp) (sub_nonneg.mpr au)]
  let k := max 0 (B.b0-B.a1)
  have kc : 0≤realUnit k := fixed_lower_nil (le_max_left _ _)
  have kU : realUnit k≤x.b-x.a := by simp only [k,realUnit_max,realUnit_zero,realUnit_sub];exact max_le (sub_nonneg.mpr Ab) (sub_le_sub bl au)
  have prod := (rounded_product_lower k rr).trans
    ((mul_le_mul_of_nonneg_left ratio kc).trans (mul_le_mul_of_nonneg_right kU rn))
  have lbp : 0<B.b0 := by omega
  have invb := rounded_ratio_upper (x:=S) lbp
  rw [realUnit_scale] at invb
  have hiInv := (one_div_le_one_div_of_le lp bl).trans invb
  have fac := rounded_product_upper B.h1 (S+ru S B.b0)
  simp only [realUnit_add,realUnit_scale] at fac
  have pp : 0<1+x.h*(1+1/x.b) := by positivity
  have den : 1+x.h*(1+1/x.b)≤realUnit (S+mu B.h1 (S+ru S B.b0)) := by
    simp only [realUnit_add,realUnit_scale]
    exact add_le_add_right ((mul_le_mul hu (add_le_add_right hiInv 1) (by positivity) Hp).trans fac) _
  have facB := signed_ratio_down (n:=S) pp (N:=1) zero_le_one realUnit_scale.le den
  have fp : 0≤realUnit (rd S (S+mu B.h1 (S+ru S B.b0))) := by
    apply fixed_lower_nil
    apply Int.ediv_nonneg (by decide : 0≤S*S)
    exact (unit_pos_iff_int_pos.mp (pp.trans_le den)).le
  have full := (rounded_product_lower (md k rr) (rd S (S+mu B.h1 (S+ru S B.b0)))).trans
    (mul_le_mul prod facB fp (mul_nonneg (sub_nonneg.mpr Ab) rn))
  dsimp only
  simp only [realUnit_add,realUnit_scale]
  exact add_le_add (add_le_add_right mf _) full

end
end VolumePaper.PairEnd.DirectCover
