import VolumePaper.PairEndDirectBoxBasic

namespace VolumePaper.PairEnd.DirectCover
noncomputable section

theorem box_missing_mass (B : Box) (x : Point) (insideB : inside B x) (f : feasible x) :
    realUnit (bounds B).miss≤1-x.a-x.j := by
  change realUnit (max 0 (S-B.a1-B.j1))≤_
  simp only [realUnit_max,realUnit_zero,realUnit_sub,realUnit_scale]
  exact max_le (by linarith only [f.2.2]) (by linarith only [(enclosed_real insideB.2.2.1).2,(enclosed_real insideB.2.2.2).2])

theorem box_surrogate_lower (B : Box) (x : Point) (insideB : inside B x) (ap : 0≤x.a) (jp : 0≤x.j) :
    realUnit (bounds B).ul≤(1-x.a^2-x.j^2)/2 := by
  have H := rounded_divisor_lower (S-mu B.a1 B.a1-mu B.j1 B.j1) (y:=2) (by decide)
  have a := (mul_self_le_mul_self ap (enclosed_real insideB.2.2.1).2).trans (rounded_product_upper B.a1 B.a1)
  have j := (mul_self_le_mul_self jp (enclosed_real insideB.2.2.2).2).trans (rounded_product_upper B.j1 B.j1)
  simp only [realUnit_sub,realUnit_scale,Nat.cast_ofNat] at H
  change realUnit ((S-mu B.a1 B.a1-mu B.j1 B.j1)/2)≤_
  nlinarith only [a,j,H]

theorem box_delete_witness (B : Box) (x : Point) (insideB : inside B x) (domain : boxDomain B)
    (t : ℤ) (u : ℝ) (tu : realUnit t≤u) (u1 : u≤1) :
    realUnit (2*rd (B.b0+t) (B.b0+S))≤2*(x.b+u)/(x.b+1) := by
  have lo : 0<B.b0 := lt_of_lt_of_le (by decide) domain.1
  have H := tilted_payoff_box B.b0 S t x.b 1 u (realUnit_pos lo)
    (enclosed_real insideB.1).1 zero_le_one realUnit_scale.ge tu u1
  have eq : md S t=t := by simp [md,mul_comm S t,show S≠0 by decide]
  simpa only [eq,one_mul] using H

theorem box_tilt_witness (B : Box) (x : Point) (insideB : inside B x) (domain : boxDomain B)
    (f : feasible x) (hp : 0<x.h) (h1 : x.h≤1) (t i : ℤ) (u : ℝ) (tu : realUnit t≤u)
    (u1 : u≤1) (lo : 0 ≤ i) (hi : i≤40) :
    let theta := i*S/40
    let q := S-theta+mu theta B.h1
    let θ := (i:ℝ)/40
    let Q := 1-θ+θ*x.h
    0≤θ ∧ θ≤1 ∧
    realUnit (2*rd (B.b0+md q t) (B.b0+q))≤2*(x.b+Q*u)/(x.b+Q) ∧
    realUnit (rd B.b0 (theta+mu (S-theta) B.h1)+(bounds B).miss) ≤
      x.b/(θ+(1-θ)*x.h)+(1-x.a-x.j) := by
  let theta := i*S/40
  let θ := (i:ℝ)/40
  have eq : realUnit theta=θ := by
    dsimp [theta,θ]
    have E : i*S/40=i*25000000 := by dsimp [S];omega
    rw [E]
    simp [realUnit,S]
    ring
  have h0 : 0≤θ := div_nonneg (by exact_mod_cast lo) (by norm_num)
  have hh : θ≤1 := (div_le_one (by norm_num : (0:ℝ)<40)).mpr (by exact_mod_cast hi)
  have bh := (enclosed_real insideB.1).1
  have HU := (enclosed_real insideB.2.1).2
  have bb : 0<realUnit B.b0 := realUnit_pos (lt_of_lt_of_le (by decide) domain.1)
  have qp : 0≤1-θ+θ*x.h := add_nonneg (sub_nonneg.mpr hh) (mul_nonneg h0 hp.le)
  have hC := rounded_product_upper theta B.h1
  have qH : 1-θ+θ*x.h≤realUnit (S-theta+mu theta B.h1) := by
    simp only [realUnit_add,realUnit_sub,realUnit_scale,eq]
    exact add_le_add_right ((mul_le_mul_of_nonneg_left HU h0).trans (eq ▸ hC)) _
  refine ⟨h0,hh,tilted_payoff_box _ _ _ _ _ _ bb bh qp qH tu u1,?_⟩
  have p : 0<θ+(1-θ)*x.h := by
    rcases eq_or_lt_of_le h0 with z|hz
    · rw [←z];simpa using hp
    · exact add_pos_of_pos_of_nonneg hz (mul_nonneg (sub_nonneg.mpr hh) hp.le)
  have H := rounded_product_upper (S-theta) B.h1
  simp only [realUnit_sub,realUnit_scale,eq] at H
  have den : θ+(1-θ)*x.h≤realUnit (theta+mu (S-theta) B.h1) := by
    rw [realUnit_add,eq]
    exact add_le_add_right ((mul_le_mul_of_nonneg_left HU (sub_nonneg.mpr hh)).trans H) _
  rw [realUnit_add]
  exact add_le_add (signed_ratio_down p (bb.le.trans bh) bh den) (box_missing_mass B x insideB f)

end
end VolumePaper.PairEnd.DirectCover
