import VolumePaper.PairEndCoverTerms
import Mathlib.Tactic.Ring

namespace VolumePaper.PairEnd.Cover

/-- The four scalar strict inequalities for the two-block orientation. -/
def BlockMerits (a t s w r e₀ e d : ℝ) : Prop :=
  let p := 1-d*w
  0 < p ∧
    (0<t → 3*e*p*(s+p*r) > 3*e₀+2*s*p*r+p^2*r^2) ∧
    e*(p*r+3*a)>4*a*r ∧ 3*e*d>1+d*r ∧
    3*e*(p*(1+d*r)+d*(3*a+p*r))>2*(3*a+p*r)*(1+d*r)

structure PhysicalProfile (x : Point) (e : ℝ) : Prop where
  aRange : 1/3≤x.a ∧ x.a≤2/3
  tRange : 0≤x.t ∧ x.t≤2/3
  lRange : 0≤x.l ∧ x.l≤1
  zRange : 0≤x.z ∧ x.z≤1
  feasible : x.a≤1-x.t
  ordered : (1-x.t-x.a)*(1+x.l)/2≤x.a
  eRange : 0≤e ∧ e≤1
  momentBounds :
    let s := 1-x.t
    let b := (s-x.a)*(1+x.l)/2
    let c := (s-x.a)*(1-x.l)/2
    let w := x.t*x.z
    let q := min c w
    (1-x.a^2-b^2-c^2-w*q)/2≤e ∧ (1-x.a*s-w*q)/2≤e ∧
      x.a*(s-x.a)+b*c+s*x.t+x.t*(x.t-x.z*q)/2≤e

def RealMerits (x : Point) (e : ℝ) : Prop :=
  let s := 1-x.t
  let b := (s-x.a)*(1+x.l)/2
  let c := (s-x.a)*(1-x.l)/2
  let w := x.t*x.z
  let r := x.t*(1-x.z)
  let e₀ := x.a*(s-x.a)+b*c
  3*e>1 ∨ 3*e>2*(1-x.a) ∨
    ∃ i : ℕ, 16≤i ∧ i≤64 ∧ BlockMerits x.a x.t s w r e₀ e ((i:ℝ)/16)

private noncomputable abbrev EvalAt (x : Point) (e : ℝ) := ev x (ev x 0 0 Ebase) e

private theorem small_nonneg (x : Point) {e : ℝ} (h : PhysicalProfile x e) :
    0 ≤ x.t-x.z*min ((1-x.t-x.a)*(1-x.l)/2) (x.t*x.z) := by
  have ht := h.tRange.1
  have hz := h.zRange
  have hh : x.t*x.z≤x.t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr hz.2)]
  have hq := min_le_right ((1-x.t-x.a)*(1-x.l)/2) (x.t*x.z)
  calc
    0 ≤ x.t-x.z*x.t := by nlinarith [mul_nonneg ht (sub_nonneg.mpr hz.2)]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (hq.trans hh) hz.1]

private theorem tadd (u v : Term) : u+v=.plus u v := rfl
private theorem tsub (u v : Term) : u-v=.minus u v := rfl
private theorem tmul (u v : Term) : u*v=.times u v := rfl
private theorem tnum (n : ℕ) : (OfNat.ofNat n : Term)=.num n := rfl

local macro "unpack" : tactic => `(tactic|
  simp only [EvalAt,A,T,L,Z,Core,Rest,Beta,Gamma,W,R,Q,Small,Ebase,Ecap,E₁,E₂,E₃,
    diagonalTerm,isolatedTerm,pTerm,dTerm,gTerm,crossTerm,sameTerm,secTerm,mixedTerm,
    tadd,tsub,tmul,tnum,ev,
    Int.cast_ofNat,Int.cast_natCast,Nat.cast_ofNat,Int.cast_zero,Int.cast_one,
    Nat.cast_zero,Nat.cast_one] at *)

theorem physical_to_profile (x : Point) (e : ℝ) (h : PhysicalProfile x e) : Profile x e := by
  have hn := h.feasible
  have hr : 0≤1-x.t-x.a := sub_nonneg.mpr hn
  have hc := small_nonneg x h
  have ha : 0≤x.a := by linarith [h.aRange.1]
  have hb : 0≤(1-x.t-x.a)*(1+x.l)/2 := by have := h.lRange.1; positivity
  have hg : 0≤(1-x.t-x.a)*(1-x.l)/2 := by
    have : 0≤1-x.l := sub_nonneg.mpr h.lRange.2
    positivity
  have hbg : (1-x.t-x.a)*(1+x.l)/2+(1-x.t-x.a)*(1-x.l)/2=1-x.t-x.a := by ring
  have hm := h.momentBounds
  dsimp only at hm
  refine ⟨h.eRange.1,h.eRange.2,?_,?_,?_,?_,?_⟩
  all_goals
    unpack
    try simp only [max_eq_right hr, max_eq_right hc] at *
  · positivity
  · nlinarith [sq_nonneg (x.a-(1-x.t-x.a)*(1+x.l)/2),
      sq_nonneg (x.a-(1-x.t-x.a)*(1-x.l)/2),
      sq_nonneg ((1-x.t-x.a)*(1+x.l)/2-(1-x.t-x.a)*(1-x.l)/2)]
  · simpa only [sq] using hm.1
  · exact hm.2.1
  · exact hm.2.2

private theorem cross_conversion (t z s w r p d small e₀ e : ℝ)
    (hs : s=1-t) (hw : w=t*z) (hr : r=t*(1-z)) (hp : p=1-d*w)
    (ht : 0<t) (hp0 : 0<p) (hs0 : 0≤s) (hr0 : 0≤r)
    (hm : e₀+s*t+t*small/2≤e)
    (hcross : 0<(3*(s*p)*(s+p*r)-3*(e₀*(d+p*(1+d*r))))*z+
      ((p*s)*(3*(s+p*r)-2)-p*p*r)*(1-z)+3*(small*p)*(s+p*r)/2) :
    3*e*p*(s+p*r)>3*e₀+2*s*p*r+p^2*r^2 := by
  have hid :
      t*((3*(s*p)*(s+p*r)-3*(e₀*(d+p*(1+d*r))))*z+
        ((p*s)*(3*(s+p*r)-2)-p*p*r)*(1-z)+3*(small*p)*(s+p*r)/2) =
        3*(e₀+s*t+t*small/2)*p*(s+p*r)-(3*e₀+2*s*p*r+p^2*r^2) := by
    subst s w r p
    ring
  have hh := mul_pos ht hcross
  rw [hid] at hh
  have hg : 0≤s+p*r := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (mul_nonneg hp0.le hg)]

theorem real_merits_of_leaf (x : Point) (e : ℝ) (h : PhysicalProfile x e)
    (b : Box) (m : Mark) (hb : inside b x) (hm : semanticPass b m=true) : RealMerits x e := by
  have hpr := physical_to_profile x e h
  have pos (f : Term) (hf : positive b f = true) :
      0 < EvalAt x e f := positive_sound hb hpr _ hf
  have hn : 0≤1-x.t-x.a := sub_nonneg.mpr h.feasible
  have hsmall := small_nonneg x h
  have horder := h.ordered
  have hmom := h.momentBounds
  dsimp only at hmom
  cases m with
  | empty =>
    rcases Bool.or_eq_true_iff.mp hm with hh|hh
    · have hh' := pos (A-Core) hh
      unpack
      linarith
    · have hh' := pos (Beta-A) hh
      unpack
      rw [max_eq_right hn] at hh'
      linarith
  | diagonal =>
    left
    have ht := pos diagonalTerm hm
    unpack
    linarith
  | isolated =>
    right; left
    have ht := pos isolatedTerm hm
    unpack
    linarith
  | block i =>
    simp only [semanticPass,Bool.and_eq_true,decide_eq_true_eq] at hm
    obtain ⟨⟨⟨⟨⟨hindex,hp⟩,hc⟩,h₁⟩,h₂⟩,h₃⟩ := hm
    right; right
    refine ⟨i,hindex.1,hindex.2,?_⟩
    have hpos := pos _ hp
    have hcross := pos _ hc
    have hone := pos _ h₁
    have htwo := pos _ h₂
    have hthree := pos _ h₃
    dsimp only [BlockMerits]
    unpack
    simp only [max_eq_right hn, max_eq_right hsmall] at *
    refine ⟨hpos,?_,by linarith,by linarith,by linarith⟩
    intro ht
    apply cross_conversion x.t x.z (1-x.t) (x.t*x.z) (x.t*(1-x.z))
      (1-(i:ℝ)/16*(x.t*x.z)) ((i:ℝ)/16) _ _ e rfl rfl rfl rfl ht hpos
    · linarith [h.tRange.2]
    · exact mul_nonneg h.tRange.1 (sub_nonneg.mpr h.zRange.2)
    · exact hmom.2.2
    · simpa only [mul_assoc] using hcross

end VolumePaper.PairEnd.Cover

