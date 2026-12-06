import VolumePaper.PairEndDirectBoxBasic
import VolumePaper.PairEndDirectDeterminant

namespace VolumePaper.PairEnd.DirectCover
open VolumePaper.PairEnd
noncomputable section

private theorem upper_signed_ratio {n d : ℤ} {N D : ℝ} (dp : 0<d) (np : 0≤N) (ncap : N≤realUnit n)
    (dcap : realUnit d≤D) : N/D≤realUnit (ru n d) :=
  ((div_le_div_of_nonneg_left np (realUnit_pos dp) dcap).trans
    (div_le_div_of_nonneg_right ncap (realUnit_pos dp).le)).trans (rounded_ratio_upper dp)

theorem det_endpoint_signed (B : Box) (x : Point) (dm : boxDomain B) (ix : inside B x)
    (f : feasible x) (hp : 0≤x.h) (g e K : ℤ) (gp : 0≤realUnit g)
    (ge : realUnit g≤realUnit e) (ok : detEnd B g e K=true) :
    realUnit K≤1+determinantMerit x.b x.h x.a (realUnit g) (realUnit e) := by
  let E := realUnit e
  let G := realUnit g
  let T := updiv (mu (3*S+B.h1) e) 4-md (S-B.h1) g/2
  let dl := md g (e-g)
  let du := mu g (e-g)
  let c := max 0 (md B.b0 (S+B.h0)-2*mu B.a1 B.h1)
  let nu := e-ru (mu B.a1 T) B.b0+rd (md c dl) (mu B.b1 B.b1)
  let de := S+ru T B.b0+ru (mu B.h1 du) (md B.b0 B.b0)
  change decide (0<nu ∧ K≤S+rd nu de)=true at ok
  obtain ⟨pn,kb⟩ := of_decide_eq_true ok
  obtain ⟨B0,B1⟩ := enclosed_real ix.1
  obtain ⟨H0,H1⟩ := enclosed_real ix.2.1
  obtain ⟨A0,A1⟩ := enclosed_real ix.2.2.1
  have lp : 0<B.b0 := lt_of_lt_of_le (by decide) dm.1
  have bp := (realUnit_pos lp).trans_le B0
  have hlo := fixed_lower_nil dm.2.2.1
  have hhi := hp.trans H1
  have h1 := (realUnit_mono dm.2.2.2.1).trans_eq realUnit_scale
  have Ap := (fixed_lower_nil dm.2.2.2.2.1).trans A0
  have ep : 0≤E := gp.trans ge
  let t := determinantT x.h G E
  let d := G*(E-G)
  let C := x.b*(1+x.h)-2*x.a*x.h
  have t0 : 0≤t := by
    dsimp only [t,determinantT,G,E]
    nlinarith only [gp,ge,mul_nonneg hp gp,mul_nonneg hp (gp.trans ge)]
  have d0 : 0≤d := mul_nonneg gp (sub_nonneg.mpr ge)
  have C0 : 0≤C := by
    dsimp only [C]
    nlinarith only [mul_nonneg bp.le (sub_nonneg.mpr (H1.trans h1)),mul_nonneg hp (sub_nonneg.mpr f.1)]
  have tU : t≤realUnit T := by
    have a := rounded_divisor_upper (mu (3*S+B.h1) e) (y:=4) (by decide)
    have b := rounded_divisor_lower (md (S-B.h1) g) (y:=2) (by decide)
    have c := rounded_product_upper (3*S+B.h1) e
    have d := rounded_product_lower (S-B.h1) g
    simp at a b c d
    rw [show realUnit T=realUnit (updiv (mu (3*S+B.h1) e) 4)-realUnit (md (S-B.h1) g/2) from realUnit_sub _ _]
    dsimp only [t,determinantT,G,E]
    nlinarith only [a,b,c,d,mul_nonneg (sub_nonneg.mpr H1) (add_nonneg ep gp),
      mul_nonneg (sub_nonneg.mpr H1) gp]
  have TU := t0.trans tU
  have dL : realUnit dl≤d := by simpa [dl,d,E,G] using rounded_product_lower g (e-g)
  have dU : d≤realUnit du := by simpa [du,d,E,G] using rounded_product_upper g (e-g)
  have c0 : 0≤realUnit c := fixed_lower_nil (le_max_left _ _)
  have cL : realUnit c≤C := by
    simp only [c,realUnit_max,realUnit_zero,realUnit_sub,unit_int_multiple,Int.cast_ofNat]
    apply max_le C0
    have a := rounded_product_lower B.b0 (S+B.h0)
    have b := rounded_product_upper B.a1 B.h1
    simp at a
    have i := mul_le_mul B0 (add_le_add_right H0 1) (by linarith) bp.le
    have j := mul_le_mul A1 H1 hp (Ap.trans A1)
    dsimp only [C]
    linarith only [a,b,i,j]
  have sqlo : 0<md B.b0 B.b0 := by
    change 0<B.b0*B.b0/S
    suffices 1≤B.b0*B.b0/S by omega
    apply (Int.le_ediv_iff_mul_le (by decide : 0<S)).mpr
    have t := mul_le_mul dm.1 dm.1 (by norm_num) lp.le
    norm_num [S] at *;omega
  have sql := (rounded_product_lower B.b0 B.b0).trans (mul_self_le_mul_self (realUnit_pos lp).le B0)
  have squ := (mul_self_le_mul_self bp.le B1).trans (rounded_product_upper B.b1 B.b1)
  have u1 := upper_signed_ratio lp (mul_nonneg Ap t0)
    ((mul_le_mul A1 tU t0 (Ap.trans A1)).trans (rounded_product_upper B.a1 T)) B0
  have l2 := signed_ratio_down (n:=md c dl) (d:=mu B.b1 B.b1) (mul_pos bp bp) (mul_nonneg C0 d0)
    ((rounded_product_lower c dl).trans ((mul_le_mul_of_nonneg_left dL c0).trans (mul_le_mul_of_nonneg_right cL d0))) squ
  have numerator : realUnit nu≤determinantNumerator x.b x.h x.a G E := by
    simp only [nu,realUnit_add,realUnit_sub,determinantNumerator]
    linarith only [u1,l2]
  have pN := (realUnit_pos pn).trans_le numerator
  have u2 := upper_signed_ratio lp t0 tU B0
  have u3 := upper_signed_ratio sqlo (mul_nonneg hp d0)
    ((mul_le_mul H1 dU d0 hhi).trans (rounded_product_upper B.h1 du)) sql
  have denominator : determinantDenominator x.b x.h G E≤realUnit de := by
    simp only [de,realUnit_add,realUnit_scale,determinantDenominator]
    linarith only [u2,u3]
  have pd : 0<determinantDenominator x.b x.h G E := by
    change 0<1+t/x.b+x.h*d/(x.b*x.b);positivity
  have top := signed_ratio_down pd pN.le numerator denominator
  have Kb := realUnit_mono kb
  rw [realUnit_add,realUnit_scale] at Kb
  exact Kb.trans (add_le_add_right top 1)

end
end VolumePaper.PairEnd.DirectCover
