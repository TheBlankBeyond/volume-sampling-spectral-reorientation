import VolumePaper.PairEndDirectBoxBasic
import VolumePaper.PairEndDirectGroupMerits

namespace VolumePaper.PairEnd.DirectCover
noncomputable section

private theorem symmetric_one_term (l b a A s t : ℝ) (lp : 0<l) (lb : l≤b)
    (ap : 0≤a) (aA : a≤A) (ab : a≤b) (sp : 0≤s) (st : s≤t) :
    max 0 (l-A)*(s/(l+s)) ≤ (b-a)*(t/(b+t)) := by
  have bp := lp.trans_le lb
  have tp := sp.trans st
  have d := add_pos_of_pos_of_nonneg lp sp
  have d' := add_pos_of_pos_of_nonneg bp tp
  rcases le_total l A with he|he
  · rw [max_eq_left (sub_nonpos.mpr he),zero_mul]
    exact mul_nonneg (sub_nonneg.mpr ab) (div_nonneg tp d'.le)
  · rw [max_eq_right (sub_nonneg.mpr he)]
    have cmp : (l-A)*(s/(l+s))≤(l-a)*(s/(l+s)) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left aA l) (div_nonneg sp d.le)
    apply cmp.trans
    rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ d d']
    have dif := mul_nonneg (sub_nonneg.mpr lb) (mul_nonneg sp (add_nonneg ap tp))
    have dif' := mul_nonneg (sub_nonneg.mpr st) (mul_nonneg lp.le (sub_nonneg.mpr (aA.trans he)))
    have extra := mul_nonneg (sub_nonneg.mpr st) (mul_nonneg (sub_nonneg.mpr lb) lp.le)
    nlinarith only [dif,dif',extra]

/-- Signed outward comparison of the symmetric grouped lower bound. The
lower-end head appears in both numerator and denominator of each term. -/
theorem symmetric_box_merit (B : Box) (x : Point) (D : boxDomain B) (inB : inside B x)
    (f : feasible x) (z g : ℤ) (η : ℝ) (zl : 0≤realUnit z) (fl : 0≤realUnit g)
    (gb : realUnit g≤1) (rt : 1+realUnit z≤η) :
    let w := S+z-g
    realUnit (S+md (max 0 (B.b0-B.a1)) (rd w (B.b0+w)+rd g (B.b0+g)))≤
      1+symmetricMerit x.b x.a (realUnit g) η := by
  let w := S+z-g
  let c := max 0 (B.b0-B.a1)
  let l := realUnit B.b0
  let G := realUnit g
  let s := realUnit w
  have al := enclosed_real inB.2.2.1
  have bl := (enclosed_real inB.1).1
  have Ap := (fixed_lower_nil D.2.2.2.2.1).trans al.1
  have lp := realUnit_pos (lt_of_lt_of_le (by decide) D.1)
  have y : s=1+realUnit z-G := by simp [s,w,G]
  have sp : 0≤s := by rw [y];linarith only [zl,gb]
  have se : s≤η-G := by rw [y];linarith only [rt]
  have cu : realUnit c=max 0 (l-realUnit B.a1) := by simp [c,l]
  have cp : 0≤realUnit c := fixed_lower_nil (le_max_left _ _)
  have den k (p : 0≤realUnit k) : 0<B.b0+k := unit_pos_iff_int_pos.mp (by rw [realUnit_add];linarith)
  have wR := rounded_ratio_lower (x:=w) (den w sp)
  have gR := rounded_ratio_lower (x:=g) (den g fl)
  rw [realUnit_add] at wR gR
  have L := rounded_product_lower c (rd w (B.b0+w)+rd g (B.b0+g))
  rw [realUnit_add] at L
  have q := L.trans (mul_le_mul_of_nonneg_left (add_le_add wR gR) cp)
  have W := symmetric_one_term l x.b x.a (realUnit B.a1) s (η-G) lp bl Ap al.2 f.1 sp se
  have V := symmetric_one_term l x.b x.a (realUnit B.a1) G G lp bl Ap al.2 f.1 fl le_rfl
  dsimp only
  rw [realUnit_add,realUnit_scale]
  apply add_le_add_right _ _
  apply q.trans
  rw [cu,mul_add]
  unfold symmetricMerit
  rw [mul_add]
  exact add_le_add W V

end
end VolumePaper.PairEnd.DirectCover
