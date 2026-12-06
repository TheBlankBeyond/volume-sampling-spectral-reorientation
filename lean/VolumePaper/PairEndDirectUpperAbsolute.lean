import VolumePaper.PairEndDirectRounded
import VolumePaper.PairEndDirectDustEndpoint

namespace VolumePaper.PairEnd.DirectCover
open VolumePaper.PairEnd
noncomputable section

theorem realUnit_nonneg {y : ℤ} (h : 0≤y) : 0≤realUnit y := by
  simpa using realUnit_mono h

theorem realUnit_pos_iff {y : ℤ} : 0<realUnit y ↔ 0<y := by
  unfold realUnit
  rw [div_pos_iff_of_pos_right fixedScale_pos]
  exact_mod_cast (Iff.rfl : 0<y ↔ 0<y)

theorem rounded_prod_self_le {x : ℤ} (x0 : 0≤x) (xs : x≤S) : mu x x≤x := by
  unfold mu updiv
  rw [neg_le_iff_add_nonneg]
  have h : -x≤(-(x*x))/S := (Int.le_ediv_iff_mul_le (by decide)).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_right xs x0])
  linarith

theorem rounded_mul_nonneg {x y : ℤ} (x0 : 0≤x) (y0 : 0≤y) : 0≤md x y :=
  Int.ediv_nonneg (mul_nonneg x0 y0) (by decide)

theorem rounded_abs_den_pos (B : Box) (b : 0<B.b1) (h : 0≤B.h0)
    (a : 0≤B.a0) (j : 0≤B.j0) (m : B.a0+B.j0≤S) :
    let absu := (S-mu B.a0 B.a0-mu B.j0 B.j0)/2
    0<md B.b1 (B.b1+S)+md B.h0 (B.b1+absu) := by
  dsimp only
  have lo := rounded_prod_self_le a (by omega : B.a0≤S)
  have hi := rounded_prod_self_le j (by omega : B.j0≤S)
  have t : 0≤(S-mu B.a0 B.a0-mu B.j0 B.j0)/2 :=
    Int.ediv_nonneg (by omega) (by norm_num)
  have first : B.b1≤md B.b1 (B.b1+S) := by
    unfold md
    apply (Int.le_ediv_iff_mul_le (by decide)).mpr
    nlinarith only [sq_nonneg B.b1]
  exact add_pos_of_pos_of_nonneg (b.trans_le first) (rounded_mul_nonneg h (by omega))

/-- Exact outward rounding of the absolute normalizer in the direct-pair
certificate, for every real point enclosed by the integer box. -/
theorem rounded_absolute_dust (B : Box) (x : Point) (bx : inside B x)
    (f : feasible x) (bp : 0<x.b) (h1 : x.h≤1)
    (hz : 0≤B.h0) (az : 0≤B.a0) (jz : 0≤B.j0) :
    (7:ℝ)/3*dustQuot x.b x.h x.a x.j+9/2000≤realUnit (bounds B).absolute := by
  obtain ⟨hb,hh,ha,hj⟩ := bx
  obtain ⟨fab,fja,mass⟩ := f
  let b := realUnit B.b1
  let h := realUnit B.h0
  let a := realUnit B.a0
  let j := realUnit B.j0
  let r := S-B.a0-B.j0
  let uhi := updiv (S-md B.a0 B.a0-md B.j0 B.j0) 2
  let ulo := (S-mu B.a0 B.a0-mu B.j0 B.j0)/2
  let vv := mu (mu B.a0 B.j0) r+updiv (mu (B.a0+B.j0) (mu r r)) 2+
      updiv (mu (mu r r) r) 6
  let Nu := mu B.b1 (B.b1+uhi)+mu B.h0 (mu B.b1 uhi+vv)
  let De := md B.b1 (B.b1+S)+md B.h0 (B.b1+ulo)
  have b0 : 0<b := bp.trans_le (enclosed_real hb).2
  have h0 : 0≤h := realUnit_nonneg hz
  have a0 : 0≤a := realUnit_nonneg az
  have j0 : 0≤j := realUnit_nonneg jz
  have am : a+j≤1 := by linarith only [(enclosed_real ha).1,(enclosed_real hj).1,mass]
  have rr : realUnit r=1-a-j := by simp [r,a,j]
  have r0 : 0≤realUnit r := by rw [rr]; linarith only [am]
  have mi : B.a0+B.j0≤S := by
    have t : realUnit (B.a0+B.j0)≤realUnit S := by simpa only [realUnit_add,realUnit_scale] using am
    unfold realUnit at t
    exact_mod_cast (div_le_div_iff_of_pos_right fixedScale_pos).mp t
  have b1 : 0<B.b1 := realUnit_pos_iff.mp b0
  have dp : 0<De := rounded_abs_den_pos B b1 hz az jz mi
  have ee := dust_box_endpoint bp (enclosed_real hb).2 h0 (enclosed_real hh).1 h1
    a0 (enclosed_real ha).1 j0 (enclosed_real hj).1 fab fja mass
  obtain ⟨u0,_,v0,_⟩ := dust_moment_bounds a0 j0 am
  have upU : dustU a j≤realUnit uhi := by
    have s₁ := rounded_product_lower B.a0 B.a0
    have s₂ := rounded_product_lower B.j0 B.j0
    have s₃ := rounded_divisor_upper (S-md B.a0 B.a0-md B.j0 B.j0) (y:=2) (by decide)
    simp only [a,j,dustU,pow_two]
    simp only [realUnit_sub,realUnit_scale,Nat.cast_ofNat] at s₃
    linarith only [s₁,s₂,s₃]
  have lowU : realUnit ulo≤dustU a j := by
    have s₁ := rounded_product_upper B.a0 B.a0
    have s₂ := rounded_product_upper B.j0 B.j0
    have s₃ := rounded_divisor_lower (S-mu B.a0 B.a0-mu B.j0 B.j0) (y:=2) (by decide)
    simp only [a,j,dustU,pow_two]
    simp only [realUnit_sub,realUnit_scale,Nat.cast_ofNat] at s₃
    linarith only [s₁,s₂,s₃]
  have upV : dustV a j≤realUnit vv := by
    have V : dustV a j=a*j*realUnit r+(a+j)*(realUnit r)^2/2+(realUnit r)^3/6 := by
      rw [rr]; unfold dustV; ring
    have ar : a*j*realUnit r≤realUnit (mu (mu B.a0 B.j0) r) :=
      (mul_le_mul_of_nonneg_right (rounded_product_upper B.a0 B.j0) r0).trans
        (rounded_product_upper (mu B.a0 B.j0) r)
    have sq : (realUnit r)^2≤realUnit (mu r r) := by
      rw [pow_two]; exact rounded_product_upper r r
    have Q : (a+j)*(realUnit r)^2≤realUnit (mu (B.a0+B.j0) (mu r r)) := by
      have t := (mul_le_mul_of_nonneg_left sq (add_nonneg a0 j0)).trans
        (by simpa only [realUnit_add] using rounded_product_upper (B.a0+B.j0) (mu r r))
      exact t
    have C : (realUnit r)^3≤realUnit (mu (mu r r) r) := by
      rw [pow_succ]
      exact (mul_le_mul_of_nonneg_right sq r0).trans (rounded_product_upper (mu r r) r)
    have e2 := rounded_divisor_upper (mu (B.a0+B.j0) (mu r r)) (y:=2) (by decide)
    have e3 := rounded_divisor_upper (mu (mu r r) r) (y:=6) (by decide)
    simp only [V,vv,realUnit_add]
    push_cast at e2 e3
    linarith only [ar,Q,C,e2,e3]
  have upN : b*(b+dustU a j)+h*(b*dustU a j+dustV a j)≤realUnit Nu := by
    have bone := (mul_le_mul_of_nonneg_left (add_le_add le_rfl upU) b0.le).trans
      (by simpa only [realUnit_add] using rounded_product_upper B.b1 (B.b1+uhi))
    have btwo := (mul_le_mul_of_nonneg_left
      (add_le_add ((mul_le_mul_of_nonneg_left upU b0.le).trans (rounded_product_upper B.b1 uhi)) upV)
      h0).trans (by simpa only [realUnit_add] using rounded_product_upper B.h0 (mu B.b1 uhi+vv))
    simpa only [Nu,realUnit_add] using add_le_add bone btwo
  have lowD : realUnit De≤b*(b+1)+h*(b+dustU a j) := by
    have one := rounded_product_lower B.b1 (B.b1+S)
    have two := (rounded_product_lower B.h0 (B.b1+ulo)).trans (by
      simp only [realUnit_add]; exact mul_le_mul_of_nonneg_left (add_le_add le_rfl lowU) h0)
    simpa only [De,realUnit_add,realUnit_scale] using add_le_add one two
  have enc : dustQuot b h a j≤realUnit (ru Nu De) := by
    refine (le_trans ?_ (rounded_ratio_upper dp))
    unfold dustQuot
    have rn : 0≤b*(b+dustU a j)+h*(b*dustU a j+dustV a j) := by positivity
    calc
      _ ≤ (b*(b+dustU a j)+h*(b*dustU a j+dustV a j))/realUnit De :=
        div_le_div_of_nonneg_left rn (realUnit_pos dp) lowD
      _ ≤ _ := div_le_div_of_nonneg_right upN (realUnit_pos dp).le
  have en := (mul_le_mul_of_nonneg_left (ee.trans enc) (by norm_num : (0:ℝ)≤7)).trans
    (by simpa [show realUnit (7*S)=7 by norm_num [S,realUnit]] using
      rounded_product_upper (7*S) (ru Nu De))
  have out := rounded_divisor_upper (mu (7*S) (ru Nu De)) (y:=3) (by decide)
  have fixed : realUnit 4500000=9/2000 := by norm_num [realUnit,S]
  change _≤realUnit (updiv (mu (7*S) (ru Nu De)) 3+4500000)
  rw [realUnit_add,fixed]
  push_cast at out
  linarith only [en,out]

#print axioms rounded_absolute_dust
end
end VolumePaper.PairEnd.DirectCover
