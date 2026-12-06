import VolumePaper.PairEndFiveSpectralBox
import VolumePaper.PairEndFiveTailMean

namespace VolumePaper.PairEnd.FiveSpectral
open Finset VolumePaper.Model
open scoped BigOperators
noncomputable section

theorem rationalEndpoints (I : Interval) (v : ℝ) (h : holds I v) :
    (q I.lo:ℝ)≤v ∧ v≤(q I.hi:ℝ) := by
  have s : 0<(S:ℝ) := by norm_num [S]
  simp only [holds,q,Rat.cast_div,Rat.cast_intCast,div_le_iff₀ s,le_div_iff₀ s,
    mul_comm v (S:ℝ)] at h ⊢
  exact h

def lowerAtom (B : Box) (third : Bool) : ℝ :=
  max (q B.a.lo:ℝ) (if third then (q B.f.lo:ℝ) else 0)

def lowerSecond (B : Box) (third : Bool) : ℝ :=
  max (q B.j.lo:ℝ) (if third then (q B.f.lo:ℝ) else 0)

def capThird (B : Box) (third : Bool) : ℝ :=
  if third then (q B.f.hi:ℝ) else (q B.j.hi:ℝ)

def moments (B : Box) (third : Bool) : ℝ×ℝ :=
  let x := max (max (lowerAtom B third) (lowerSecond B third)) (1/3)
  let j := max (lowerSecond B third) ((1-x)/2)
  let r := 1-x-j
  (threeTailU x j r,threeTailV x j r)

def lowerMoment (B : Box) (third : Bool) : ℝ :=
  let I := (q B.a.hi:ℝ)
  let J := (q B.j.hi:ℝ)
  let A := (q B.a.lo:ℝ)
  let t := (q B.j.lo:ℝ)
  max (max 0 ((1-I)/2)) ((1-I^2-J^2-(capThird B third)*(1-A-t))/2)

def absoluteMean (B : Box) (third : Bool) : ℝ :=
  3*exactPairMeanQuot (q B.b.hi:ℝ) (q B.h.lo:ℝ)
    (moments B third).1 (moments B third).2

def relativeMean (B : Box) (third : Bool) : ℝ :=
  finiteRelativeCap (q B.b.hi:ℝ) (q B.h.lo:ℝ) (lowerMoment B third) (moments B third).1

/-- Exact finite moment replacements for both head–tail mean envelopes
used by the analytic five-coordinate interval tests. -/
theorem analytic_target_envelopes (B : Box) (third : Bool) (v : Fin 5→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v) (mass : v 2+v 3+v 4=1)
    (h0 : 0≤B.h.lo) (fit : fits B v) :
    let U := (moments B third).1
    let u := threeTailU (v 2) (v 3) (v 4)
    0≤lowerMoment B third ∧ lowerMoment B third≤u ∧ u≤U ∧ U≤1 ∧
    y v 2≤absoluteMean B third ∧
    y v 2*((v 1+U)/(v 1+u))≤relativeMean B third := by
  let U := (moments B third).1
  let u := threeTailU (v 2) (v 3) (v 4)
  have lowb := rationalEndpoints _ _ fit.1
  have hB := rationalEndpoints _ _ fit.2.1
  have aB := rationalEndpoints _ _ fit.2.2.1
  have jB := rationalEndpoints _ _ fit.2.2.2.1
  have fB := rationalEndpoints _ _ fit.2.2.2.2
  have hj := ord (show (2:Fin 5)≤3 by decide)
  have hf := ord (show (3:Fin 5)≤4 by decide)
  have va : lowerAtom B third≤v 2 := by
    apply max_le aB.1
    split <;> first | exact fB.1.trans (hf.trans hj) | exact (vp _).le
  have vb : lowerSecond B third≤v 3 := by
    apply max_le jB.1
    split <;> first | exact fB.1.trans hf | exact (vp _).le
  have cap : v 4≤capThird B third := by
    unfold capThird
    split <;> first | exact fB.2 | exact hf.trans jB.2
  have cap0 := (vp 4).le.trans cap
  have hR : 0≤(q B.h.lo:ℝ) := by
    have z : 0≤q B.h.lo := div_nonneg (by exact_mod_cast h0) (by norm_num [S])
    exact_mod_cast z
  have massData := threeTail_clipped_bounds hf hj (vp 4).le mass va vb
  obtain ⟨c0,cb,ba,p1,p2,uU,vV⟩ := massData
  change u≤U at uU
  let x := max (max (lowerAtom B third) (lowerSecond B third)) (1/3)
  let j := max (lowerSecond B third) ((1-x)/2)
  let r := 1-x-j
  have j0 : 0≤j := c0.trans cb
  have x0 : 0≤x := j0.trans ba
  have U1 : U≤1 := by
    change threeTailU x j r≤1
    have E : x+j+r=1 := by dsimp [r]; ring
    unfold threeTailU
    nlinarith only [congrArg (fun q : ℝ=>q^2) E,sq_nonneg x,sq_nonneg j,sq_nonneg r]
  have Lu0 : 0≤lowerMoment B third := (le_max_left _ _).trans (le_max_left _ _)
  have L := five_tail_geometry v vp ord mass aB.2 jB.2 cap
  have u0 : 0≤u := add_nonneg (add_nonneg (mul_nonneg (vp 2).le (vp 3).le)
    (mul_nonneg (vp 2).le (vp 4).le)) (mul_nonneg (vp 3).le (vp 4).le)
  have Lu : lowerMoment B third≤u := by
    unfold lowerMoment
    refine max_le (max_le u0 L.1) ?_
    refine le_trans ?_ L.2
    have h := mul_le_mul_of_nonneg_left (show 1-v 2-v 3≤1-(q B.a.lo:ℝ)-(q B.j.lo:ℝ)
      by linarith only [aB.1,jB.1]) cap0
    linarith only [h]
  have absolute := fiveMean_box_bound v vp ord mass lowb.2 hR hB.1 va vb
  have relative := five_relative_physical v vp mass uU
  refine ⟨Lu0,Lu,uU,U1,absolute,?_⟩
  exact relative.trans (finiteRelativeCap_box (vp 1) lowb.2 hR hB.1 Lu0 Lu (u0.trans uU) U1)

#print axioms analytic_target_envelopes

def momentsRat (B : Box) (third : Bool) : ℚ×ℚ :=
  let f := if third then q B.f.lo else 0
  let a := max (q B.a.lo) f
  let v := max (q B.j.lo) f
  let x := max (max a v) (1/3)
  let j := max v ((1-x)/2)
  let r := 1-x-j
  (x*j+x*r+j*r,x*j*r)

def lowerMomentRat (B : Box) (third : Bool) : ℚ :=
  let I := q B.a.hi
  let J := q B.j.hi
  let A := q B.a.lo
  let t := q B.j.lo
  let F := if third then q B.f.hi else q B.j.hi
  max (max 0 ((1-I)/2)) ((1-I^2-J^2-F*(1-A-t))/2)

def absoluteMeanRat (B : Box) (third : Bool) : ℚ :=
  let b := q B.b.hi
  let h := q B.h.lo
  let (u,v) := momentsRat B third
  3*((b*(b+u)+h*(b*u+v))/(b*(b+1)+h*(b+u)))

def relativeMeanRat (B : Box) (third : Bool) : ℚ :=
  let b := q B.b.hi
  let h := q B.h.lo
  let u := lowerMomentRat B third
  let U := (momentsRat B third).1
  let L := h*(1+u/b)/(1+b)
  3*(b+U)/(1+b)*((1+2*L/3)/(1+L))

def targetCheck (B : Box) (third : Bool) (coeff : ℚ) (K : ℤ) : Bool :=
  decide (coeff*min (absoluteMeanRat B third) (relativeMeanRat B third)≤q K)

theorem cast_absoluteMeanRat (B : Box) (third : Bool) :
    (absoluteMeanRat B third:ℝ)=absoluteMean B third := by
  cases third <;>
    simp only [absoluteMeanRat,absoluteMean,momentsRat,moments,lowerAtom,lowerSecond,
      Bool.false_eq_true,if_false,if_true,exactPairMeanQuot,threeTailU,threeTailV,
      Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_max,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat]

theorem cast_relativeMeanRat (B : Box) (third : Bool) :
    (relativeMeanRat B third:ℝ)=relativeMean B third := by
  cases third <;>
    simp only [relativeMeanRat,relativeMean,finiteRelativeCap,lowerMomentRat,lowerMoment,capThird,
      momentsRat,moments,lowerAtom,lowerSecond,Bool.false_eq_true,if_false,if_true,
      threeTailU,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_max,Rat.cast_pow,
      Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat]

theorem targetCheck_sound (B : Box) (third : Bool) (coeff : ℚ) (K : ℤ)
    (coeffPos : 0≤coeff) (valid : targetCheck B third coeff K=true)
    (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : v 2+v 3+v 4=1)
    (h0 : 0≤B.h.lo) (fit : fits B v) :
    (coeff:ℝ)*y v 2≤(q K:ℝ) := by
  obtain ⟨_,uL,uU,_,absolute,relative⟩ := analytic_target_envelopes B third v vp ord mass h0 fit
  let u := threeTailU (v 2) (v 3) (v 4)
  let U := (moments B third).1
  have u0 : 0≤u := by
    unfold u threeTailU
    exact add_nonneg
      (add_nonneg (mul_nonneg (vp 2).le (vp 3).le) (mul_nonneg (vp 2).le (vp 4).le))
      (mul_nonneg (vp 3).le (vp 4).le)
  change u≤U at uU
  have d : 1≤(v 1+U)/(v 1+u) := (one_le_div (add_pos_of_pos_of_nonneg (vp 1) u0)).mpr
    (add_le_add_right uU (v 1))
  have y0 : 0≤y v 2 := (universal_y_positive (by decide) v vp).le
  have ry : y v 2≤relativeMean B third :=
    (le_mul_of_one_le_right y0 d).trans relative
  have c0 : (0:ℝ)≤coeff := by exact_mod_cast coeffPos
  have checked : coeff*min (absoluteMeanRat B third) (relativeMeanRat B third)≤q K :=
    of_decide_eq_true valid
  have p : (coeff:ℝ)*((min (absoluteMeanRat B third) (relativeMeanRat B third):ℚ):ℝ)≤(q K:ℝ) :=
    by exact_mod_cast checked
  rw [Rat.cast_min,cast_absoluteMeanRat,cast_relativeMeanRat] at p
  exact (mul_le_mul_of_nonneg_left (le_min absolute ry) c0).trans p

#print axioms targetCheck_sound

theorem cast_momentsRat_U (B : Box) (third : Bool) :
    ((momentsRat B third).1:ℝ)=(moments B third).1 := by
  cases third <;> simp only [momentsRat,moments,lowerAtom,lowerSecond,threeTailU,
    Bool.false_eq_true,if_true,if_false,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,
    Rat.cast_max,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat]

theorem cast_lowerMomentRat (B : Box) (third : Bool) :
    (lowerMomentRat B third:ℝ)=lowerMoment B third := by
  cases third <;> simp only [lowerMomentRat,lowerMoment,capThird,Bool.false_eq_true,
    if_true,if_false,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_max,
    Rat.cast_pow,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat]
end
end VolumePaper.PairEnd.FiveSpectral
