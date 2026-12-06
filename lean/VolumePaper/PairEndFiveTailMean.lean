import VolumePaper.PairEndDirectCompactIntegration
import VolumePaper.PairEndDirectMean

namespace VolumePaper.PairEnd
open Finset VolumePaper.Model VolumePaper.Diffuse
open scoped BigOperators
noncomputable section

def threeTailU (a b c : ℝ) := a*b+a*c+b*c
def threeTailV (a b c : ℝ) := a*b*c

private theorem threeTail_transfer {x y p q c : ℝ}
    (bounds : x≤p ∧ p≤y) (h : p+q=x+y) (c0 : 0≤c) :
    threeTailU x y c≤threeTailU p q c ∧ threeTailV x y c≤threeTailV p q c := by
  have gain := mul_nonneg (sub_nonneg.mpr bounds.1) (sub_nonneg.mpr bounds.2)
  have H : p*q-x*y=(p-x)*(y-p) := by
    calc
      _ = p*(x+y-p)-x*y := by rw [show x+y-p=q by linarith]
      _ = _ := by ring
  have g : x*y≤p*q := by linarith only [gain,H]
  constructor
  · unfold threeTailU
    have e := congrArg (fun k => c*k) h
    nlinarith only [g,e]
  · exact mul_le_mul_of_nonneg_right g c0

/-- On three tails, the ordered lower bounds on the first two coordinates
give a simultaneous upper envelope for both elementary moments. -/
theorem threeTail_sorted_moments {x y z a b c : ℝ}
    (yz : z≤y) (xy : y≤x) (z0 : 0≤z) (old : x+y+z=1)
    (bc : c≤b) (ab : b≤a) (new : a+b+c=1) (ax : a≤x) (zc : z≤c) :
    threeTailU x y z≤threeTailU a b c ∧ threeTailV x y z≤threeTailV a b c := by
  have a0 : 0≤a := z0.trans (zc.trans (bc.trans ab))
  by_cases h : y≤a
  · let q := x+y-a
    have hq : a+q=y+x := by dsimp [q]; ring
    have H := threeTail_transfer ⟨h,ax⟩ hq z0
    have qb : b≤q := by dsimp [q]; linarith only [old,new,zc]
    have H' := threeTail_transfer ⟨zc,bc.trans qb⟩
      (show c+b=z+q by dsimp [q]; linarith only [old,new]) a0
    unfold threeTailU threeTailV at *
    exact ⟨by nlinarith only [H.1,H'.1],by nlinarith only [H.2,H'.2]⟩
  · let q := y+z-a
    have hq : a+q=z+y := by dsimp [q]; ring
    have H := threeTail_transfer ⟨zc.trans (bc.trans ab),(le_of_not_ge h)⟩ hq
      (z0.trans (yz.trans xy))
    have qc : q≤c := by dsimp [q]; linarith only [old,new,ab,ax]
    have H' := threeTail_transfer ⟨qc,bc.trans (ab.trans ax)⟩
      (show c+b=q+x by dsimp [q]; linarith only [old,new]) a0
    unfold threeTailU threeTailV at *
    exact ⟨by nlinarith only [H.1,H'.1],by nlinarith only [H.2,H'.2]⟩

theorem threeTail_clipped_bounds {x y z l r : ℝ}
    (yz : z≤y) (xy : y≤x) (z0 : 0≤z) (old : x+y+z=1)
    (lx : l≤x) (ry : r≤y) :
    let a := max (max l r) (1/3)
    let b := max r ((1-a)/2)
    let c := 1-a-b
    0≤c ∧ c≤b ∧ b≤a ∧ a≤x ∧ z≤c ∧
    threeTailU x y z≤threeTailU a b c ∧ threeTailV x y z≤threeTailV a b c := by
  dsimp only
  let a := max (max l r) (1/3)
  let b := max r ((1-a)/2)
  let c := 1-a-b
  change 0≤c ∧ c≤b ∧ b≤a ∧ a≤x ∧ z≤c ∧ _
  have a13 : (1:ℝ)/3≤a := le_max_right _ _
  have ax : a≤x := max_le (max_le lx (ry.trans xy)) (by linarith only [old,xy,yz])
  have ra : r≤a := (le_max_right l r).trans (le_max_left _ _)
  have ab : b≤a := max_le ra (by linarith only [a13])
  have bc : c≤b := by
    have H : (1-a)/2≤b := le_max_right _ _
    dsimp [c]; linarith only [H]
  have zc : z≤c := by
    dsimp [c,b]
    rw [le_sub_iff_add_le,add_comm,←le_sub_iff_add_le]
    exact max_le (by linarith only [old,ry,ax]) (by linarith only [old,yz,ax])
  refine ⟨z0.trans zc,bc,ab,ax,zc,?_⟩
  exact threeTail_sorted_moments yz xy z0 old bc ab
    (show a+b+(1-a-b)=1 by ring) ax zc

#print axioms threeTail_clipped_bounds

def exactPairMeanQuot (b h u v : ℝ) :=
  (b*(b+u)+h*(b*u+v))/(b*(b+1)+h*(b+u))

/-- Upper enclosure computed from finite, rather than diffuse, tail moments.
The quotient is increasing in the two moments on the realizable range. -/
theorem exactPairMean_moments {b h u v U V : ℝ} (bp : 0<b) (h0 : 0≤h)
    (u0 : 0≤u) (vb : v≤b^2) (uu : u≤U) (vv : v≤V) :
    exactPairMeanQuot b h u v≤exactPairMeanQuot b h U V := by
  have U0 := u0.trans uu
  unfold exactPairMeanQuot
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have gap : 0≤(U-u)*((1+h)*b^3+(1+h)*b^2+h^2*(b^2-v)) :=
    mul_nonneg (sub_nonneg.mpr uu) (by positivity)
  have other := mul_nonneg (sub_nonneg.mpr vv)
    (show 0≤h*(b*(b+1)+h*(b+u)) by positivity)
  nlinarith only [gap,other]

theorem exactPairMean_heads {b C h H U V : ℝ} (bp : 0<b) (bc : b≤C)
    (h0 : 0≤h) (hh : h≤H) (u0 : 0≤U) (u1 : U≤1) (vu : V≤U) (vv : V≤U^2) :
    exactPairMeanQuot b H U V≤exactPairMeanQuot C h U V := by
  have cp := bp.trans_le bc
  have hH := h0.trans hh
  have den {x z : ℝ} (xp : 0<x) (zp : 0≤z) : 0<x*(x+1)+z*(x+U) := by positivity
  unfold exactPairMeanQuot
  apply le_trans (b:=(b*(b+U)+h*(b*U+V))/(b*(b+1)+h*(b+U)))
  · rw [div_le_div_iff₀ (den bp hH) (den bp h0)]
    have diff : 0≤(H-h)*b*(b^2*(1-U)+b*(U-V)+(U^2-V)) := by
      apply mul_nonneg (mul_nonneg (sub_nonneg.mpr hh) bp.le)
      positivity
    nlinarith only [diff]
  · rw [div_le_div_iff₀ (den bp h0) (den cp h0)]
    have diff : 0≤(C-b)*(b*C*(1+h)*(1-U)+h*(b+C)*(U-V)+h*(1+h)*(U^2-V)) := by
      apply mul_nonneg (sub_nonneg.mpr bc)
      positivity
    nlinarith only [diff]

#print axioms exactPairMean_moments
#print axioms exactPairMean_heads

theorem fiveMean_expansion (v : Fin 5→ℝ) (vp : ∀i,0<v i)
    (mass : v 2+v 3+v 4=1) :
    y v 2=3*exactPairMeanQuot (v 1) (v 1/v 0)
      (threeTailU (v 2) (v 3) (v 4)) (threeTailV (v 2) (v 3) (v 4)) := by
  let r := (univ : Finset (Fin 5)).erase 0
  let s := r.erase 1
  let a := v 0
  let b := v 1
  let u := threeTailU (v 2) (v 3) (v 4)
  let t := threeTailV (v 2) (v 3) (v 4)
  have eqs : s={2,3,4} := by decide
  have a0 : 0<a := vp _
  have b0 : 0<b := vp _
  have hu : 0≤u := add_nonneg (add_nonneg (mul_nonneg (vp 2).le (vp 3).le)
    (mul_nonneg (vp 2).le (vp 4).le)) (mul_nonneg (vp 3).le (vp 4).le)
  have sum₃ (f : Fin 5→ℝ) : (∑ j∈s,f j)=f 2+f 3+f 4 := by
    rw [eqs,Finset.sum_insert (by decide : (2:Fin 5)∉({3,4}:Finset (Fin 5))),
      Finset.sum_insert (by decide : (3:Fin 5)∉({4}:Finset (Fin 5))),Finset.sum_singleton]
    ring
  have one : espOn v s 1=1 := by
    rw [show espOn v s 1=(∑k∈s,v k) by simp [espOn,powersetCard_one],sum₃,mass]
  have two : espOn v s 2=u := by
    have h := esp_two_moment v s
    rw [sum₃,sum₃] at h
    dsimp [u,threeTailU]
    nlinarith only [h]
  have three : espOn v s 3=t := by
    have h := third_symmetric_moment v s
    rw [sum₃,sum₃,sum₃] at h
    dsimp [t,threeTailV]
    nlinarith only [h]
  have hj : (1:Fin 5)∈r := by decide
  have p (k : ℕ) : espOn v r (k+1)=espOn v s (k+1)+b*espOn v s k := by
    simpa only [insert_erase hj] using esp_insert v (notMem_erase 1 r) k
  have q (k : ℕ) : elementary v (k+1)=espOn v r (k+1)+a*espOn v r k := by
    simpa only [insert_erase (mem_univ (0:Fin 5))] using esp_insert v (notMem_erase 0 univ) k
  have f1 : espOn v r 1=b+1 := by rw [p 0,one,show espOn v s 0=1 by simp [espOn]]; ring
  have f2 : espOn v r 2=b+u := by rw [p 1,one,two]; ring
  have f3 : espOn v r 3=b*u+t := by rw [p 2,three,two]; ring
  have e2 : elementary v 2=(b+1)*a+(b+u) := by rw [q 1,f2,f1]; ring
  have e3 : elementary v 3=(b+u)*a+(b*u+t) := by rw [q 2,f3,f2]; ring
  change y v 2=3*exactPairMeanQuot b (b/a) u t
  simp only [y,e2,e3,exactPairMeanQuot]
  norm_num
  field_simp [a0.ne',b0.ne',show a*(b+1)+(b+u)≠0 by positivity,
    show b*(b+1)+(b/a)*(b+u)≠0 by positivity]
  <;> ring

/-- Finite three-tail mean cap, retaining the unequal two head
eigenvalues and both ordered lower bounds on the tail. -/
theorem fiveMean_box_bound (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : v 2+v 3+v 4=1) {C h l r : ℝ}
    (Ctop : v 1≤C) (h0 : 0≤h) (hlow : h≤v 1/v 0) (lx : l≤v 2) (ry : r≤v 3) :
    let a := max (max l r) (1/3)
    let b := max r ((1-a)/2)
    let c := 1-a-b
    y v 2≤3*exactPairMeanQuot C h (threeTailU a b c) (threeTailV a b c) := by
  let A := v 2
  let B := v 3
  let F := v 4
  let a := max (max l r) (1/3)
  let b := max r ((1-a)/2)
  let c := 1-a-b
  have Fa : F≤B := ord (by decide)
  have Ba : B≤A := ord (by decide)
  have Ab : A≤v 1 := ord (by decide)
  have F0 : 0≤F := (vp _).le
  obtain ⟨c0,cb,ba,_,_,m₂,m₃⟩ := threeTail_clipped_bounds Fa Ba F0 mass lx ry
  have b0 : 0≤b := c0.trans cb
  have a0 : 0≤a := b0.trans ba
  have e : a+b+c=1 := by dsimp [c]; ring
  have t := show 0≤threeTailU a b c by unfold threeTailU; positivity
  have top : threeTailU a b c≤1 := by
    unfold threeTailU
    nlinarith only [congrArg (fun q : ℝ => q^2) e,sq_nonneg a,sq_nonneg b,sq_nonneg c]
  have v_le : threeTailV a b c≤threeTailU a b c^2 := by
    unfold threeTailV threeTailU
    conv_lhs => rw [←mul_one (a*b*c),←e]
    apply sub_nonneg.mp
    ring_nf
    positivity
  have vU : threeTailV a b c≤threeTailU a b c := v_le.trans
    (by nlinarith only [mul_nonneg t (sub_nonneg.mpr top)])
  have u0 : 0≤threeTailU A B F := add_nonneg (add_nonneg (mul_nonneg (vp 2).le (vp 3).le)
    (mul_nonneg (vp 2).le (vp 4).le)) (mul_nonneg (vp 3).le (vp 4).le)
  have bound : threeTailV A B F≤(v 1)^2 := by
    have p := mul_le_mul Ab (Ba.trans Ab) (vp _).le (vp _).le
    have upper : F≤1 := by linarith only [mass,vp 2,vp 3]
    unfold threeTailV
    calc
      A*B*F≤v 1*v 1*F := mul_le_mul_of_nonneg_right p F0
      _≤(v 1)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr upper) (sq_nonneg (v 1))]
  have hA : 0≤v 1/v 0 := div_nonneg (vp _).le (vp _).le
  have M := exactPairMean_moments (vp 1) hA u0 bound m₂ m₃
  have H := exactPairMean_heads (vp 1) Ctop h0 hlow t top vU v_le
  rw [fiveMean_expansion v vp mass]
  exact mul_le_mul_of_nonneg_left (M.trans H) (by norm_num)

#print axioms fiveMean_box_bound

theorem five_tail_geometry (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : v 2+v 3+v 4=1) {I J F : ℝ} (ha : v 2≤I) (hj : v 3≤J) (hf : v 4≤F) :
    let u := threeTailU (v 2) (v 3) (v 4)
    (1-I)/2≤u ∧ (1-I^2-J^2-F*(1-v 2-v 3))/2≤u := by
  let x := v 2
  let y := v 3
  let z := v 4
  let u := threeTailU x y z
  have x0 : 0<x := vp _
  have y0 : 0<y := vp _
  have z0 : 0<z := vp _
  have yx : y≤x := ord (by decide)
  have zy : z≤y := ord (by decide)
  have a : x^2+y^2+z^2+2*u=1 := by
    dsimp only [u,threeTailU]
    nlinarith only [congrArg (fun q : ℝ=>q^2) mass]
  have r : 1-x-y=z := by linarith only [mass]
  have suc : x^2+y^2+z^2≤x*(x+y+z) := by
    nlinarith only [mul_le_mul_of_nonneg_right yx y0.le,
      mul_le_mul_of_nonneg_right (zy.trans yx) z0.le]
  have full : x^2+y^2+z^2≤I^2+J^2+F*z := by
    nlinarith only [pow_le_pow_left₀ x0.le ha 2,pow_le_pow_left₀ y0.le hj 2,
      mul_le_mul_of_nonneg_right hf z0.le]
  rw [show x+y+z=1 from mass,mul_one] at suc
  change (1-I)/2≤u ∧ (1-I^2-J^2-F*(1-x-y))/2≤u
  rw [r]
  exact ⟨by linarith only [a,suc,ha],by linarith only [a,full]⟩

theorem five_tail_deficit (v : Fin 5→ℝ) (vp : ∀i,0<v i) (mass : v 2+v 3+v 4=1) :
    threeTailV (v 2) (v 3) (v 4)≤threeTailU (v 2) (v 3) (v 4)/3 := by
  have H (i : Fin 5) (j : Fin 5) (k : Fin 5) : v i≤1 → v i*v j*v k≤v j*v k := by
    intro x
    nlinarith only [mul_le_mul_of_nonneg_right x (mul_nonneg (vp j).le (vp k).le)]
  have a := H 2 3 4 (by linarith only [mass,vp 3,vp 4])
  have b := H 3 2 4 (by linarith only [mass,vp 2,vp 4])
  have c := H 4 2 3 (by linarith only [mass,vp 2,vp 3])
  dsimp [threeTailV,threeTailU]
  nlinarith only [a,b,c]

#print axioms five_tail_geometry
#print axioms five_tail_deficit

def finiteRelativeCap (b h u U : ℝ) :=
  let L := h*(1+u/b)/(1+b)
  3*(b+U)/(1+b)*((1+2*L/3)/(1+L))

theorem five_relative_physical (v : Fin 5→ℝ) (vp : ∀i,0<v i) (mass : v 2+v 3+v 4=1)
    {U : ℝ} (uU : threeTailU (v 2) (v 3) (v 4)≤U) :
    let b := v 1
    let u := threeTailU (v 2) (v 3) (v 4)
    y v 2*((b+U)/(b+u))≤finiteRelativeCap b (b/v 0) u U := by
  let r := (univ : Finset (Fin 5)).erase 0
  let s := r.erase 1
  let a := v 0
  let b := v 1
  let u := threeTailU (v 2) (v 3) (v 4)
  have eqs : s={2,3,4} := by decide
  have sum₃ (f : Fin 5→ℝ) : (∑ j∈s,f j)=f 2+f 3+f 4 := by
    rw [eqs,Finset.sum_insert (by decide : (2:Fin 5)∉({3,4}:Finset (Fin 5))),
      Finset.sum_insert (by decide : (3:Fin 5)∉({4}:Finset (Fin 5))),Finset.sum_singleton]
    ring
  have S : ∑ k∈s,v k=1 := by rw [sum₃,mass]
  have Ueq : espOn v s 2=u := by
    have h := esp_two_moment v s
    rw [sum₃,sum₃] at h
    dsimp [u,threeTailU]
    nlinarith only [h]
  have ap : 0<a := vp _
  have bp : 0<b := vp _
  have up : 0≤u := add_nonneg (add_nonneg (mul_nonneg (vp 2).le (vp 3).le)
    (mul_nonneg (vp 2).le (vp 4).le)) (mul_nonneg (vp 3).le (vp 4).le)
  have p := physical_relative_pair_mean v vp 0 1 (by decide) S
  dsimp only at p
  rw [show (univ.erase (0:Fin 5)).erase 1=s from rfl,Ueq] at p
  let L := (b+u)/(a*(1+b))
  have lp : 0<L := div_pos (by positivity) (by positivity)
  have u0 : 0≤U := up.trans uU
  have rat : 0≤(b+U)/(b+u) := by positivity
  have le := mul_le_mul_of_nonneg_right
    (show y v 2≤3*(b+u)/(1+b)*((1+2*L/3)/(1+L)) from
      p.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))) rat
  have eq : L=(b/a)*(1+u/b)/(1+b) := by
    dsimp [L]; field_simp [ap.ne',bp.ne',show 1+b≠0 by positivity]
  dsimp only [finiteRelativeCap]
  change y v 2*((b+U)/(b+u))≤3*(b+U)/(1+b)*((1+2*((b/a)*(1+u/b)/(1+b))/3)/
    (1+(b/a)*(1+u/b)/(1+b)))
  rw [←eq]
  refine le.trans_eq ?_
  field_simp [show b+u≠0 by positivity,show 1+b≠0 by positivity,show 1+L≠0 by positivity]
  <;> ring

theorem finiteRelativeCap_box {b C h H u_l u U : ℝ} (bp : 0<b) (bc : b≤C)
    (h0 : 0≤H) (hH : H≤h) (l0 : 0≤u_l) (lu : u_l≤u) (U0 : 0≤U) (U1 : U≤1) :
    finiteRelativeCap b h u U≤finiteRelativeCap C H u_l U := by
  have cp := bp.trans_le bc
  have hu := h0.trans hH
  let L := h*(1+u/b)/(1+b)
  let l := H*(1+u_l/C)/(1+C)
  have L0 : 0≤L := by dsimp [L]; have u0 := l0.trans lu; positivity
  have l0' : 0≤l := by dsimp [l]; positivity
  have lows : u_l/C≤u/b :=
    (div_le_div_of_nonneg_left l0 bp bc).trans (div_le_div_of_nonneg_right lu bp.le)
  have top : H*(1+u_l/C)≤h*(1+u/b) := mul_le_mul hH (add_le_add_right lows _) (by positivity) hu
  have small : l≤L :=
    (div_le_div_of_nonneg_right top (by positivity)).trans
      (div_le_div_of_nonneg_left (by have u0 := l0.trans lu; positivity) (by positivity) (by linarith))
  have factor : (1+2*L/3)/(1+L)≤(1+2*l/3)/(1+l) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [small]
  have front : 3*(b+U)/(1+b)≤3*(C+U)/(1+C) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr bc) (sub_nonneg.mpr U1)]
  exact mul_le_mul front factor (by positivity) (by positivity)

#print axioms five_relative_physical
#print axioms finiteRelativeCap_box

end
end VolumePaper.PairEnd
