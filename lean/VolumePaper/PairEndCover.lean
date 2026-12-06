import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

namespace VolumePaper.PairEnd.Cover

/-- The scale from the frozen inverse-cover certificate. Endpoints are
integers in units of 10⁻¹⁰; products round explicitly outwards. -/
def S : ℤ := 10000000000
def down (x y : ℤ) : ℤ := x*y/S
def up (x y : ℤ) : ℤ := -((-x*y)/S)

structure Interval where
  lo : ℤ
  hi : ℤ
deriving Repr, DecidableEq

structure Box where
  a : Interval
  t : Interval
  l : Interval
  z : Interval
deriving Repr, DecidableEq

inductive Axis | a | t | l | z deriving DecidableEq, Repr
inductive Mark | empty | diagonal | isolated | block (i : Nat) deriving DecidableEq, Repr

def outer : Box := ⟨⟨S/3,(2*S+2)/3⟩,⟨0,(2*S+2)/3⟩,⟨0,S⟩,⟨0,S⟩⟩

def intervalOf (B : Box) : Axis → Interval
  | .a => B.a | .t => B.t | .l => B.l | .z => B.z

def replace (B : Box) : Axis → Interval → Box
  | .a,i => {B with a:=i} | .t,i => {B with t:=i}
  | .l,i => {B with l:=i} | .z,i => {B with z:=i}

def splitBox (B : Box) (axis : Axis) (left : Bool) : Box :=
  let I := intervalOf B axis
  let m := (I.lo+I.hi)/2
  replace B axis (if left then ⟨I.lo,m⟩ else ⟨m,I.hi⟩)

structure Data where
  s : ℤ
  su : ℤ
  F : ℤ
  G : ℤ
  b : ℤ
  B : ℤ
  c : ℤ
  C : ℤ
  w : ℤ
  W : ℤ
  r : ℤ
  R : ℤ
  e0 : ℤ
  E0 : ℤ
  esmall : ℤ
  e : ℤ
deriving Repr

def data (x : Box) : Data := Id.run do
  let s := S-x.t.hi
  let su := S-x.t.lo
  let F := max 0 (s-x.a.hi)
  let G := su-x.a.lo
  let b := down F (S+x.l.lo)/2
  let B := (up G (S+x.l.hi)+1)/2
  let c := down F (S-x.l.hi)/2
  let C := (up G (S-x.l.lo)+1)/2
  let w := down x.t.lo x.z.lo
  let W := up x.t.hi x.z.hi
  let r := down x.t.lo (S-x.z.hi)
  let R := up x.t.hi (S-x.z.lo)
  let e0 := max 0 (down x.a.lo F+down b c)
  let E0 := min (up su su / 3+1) (up x.a.hi G+up B C)
  let esmall := max 0 (x.t.lo-up x.z.hi (min W C))
  let e := max (max 0 ((S-up x.a.hi x.a.hi-up B B-up C C-up W (min W C))/2))
    (max ((S-up x.a.hi su-up W (min W C))/2) (e0+down s x.t.lo+down x.t.lo esmall/2))
  return ⟨s,su,F,G,b,B,c,C,w,W,r,R,e0,E0,esmall,e⟩

def blockPass (x : Box) (v : Data) (i : ℕ) : Bool := Id.run do
  if i<16 || 64<i then return false
  let d := (i:ℤ)*S/16
  let p := S-up d v.W
  let P := S-down d v.w
  if p≤0 then return false
  let g := v.s+down p v.r
  let coeff1 := 3*down (down v.s p) g-3*up v.E0 (d+up P (S+up d v.R))
  let coeff2 := down (down p v.s) (max 0 (3*g-2*S))-
    up (up P v.su) (max 0 (2*S-3*g))-up (up P P) v.R
  let cross := down coeff1 (if 0≤coeff1 then x.z.lo else x.z.hi)+
    down coeff2 (if 0≤coeff2 then S-x.z.hi else S-x.z.lo)+3*down (down v.esmall p) g/2
  if cross≤0 then return false
  if down v.e (down p v.r+3*x.a.lo)≤4*up x.a.hi v.R then return false
  let denom := 3*x.a.hi+up P v.R
  let hd := S+up d v.R
  if 3*down v.e d≤hd then return false
  let mixed := down p (S+down d v.r)+down d (3*x.a.lo+down p v.r)
  return decide (2*up denom hd<3*down v.e mixed)

def pass (x : Box) (m : Mark) : Bool :=
  let v := data x
  match m with
  | .empty => decide (v.G<0 ∨ x.a.hi<v.b)
  | .diagonal => decide (S<3*v.e)
  | .isolated => decide (2*(S-x.a.lo)<3*v.e)
  | .block i => blockPass x v i

inductive Tree
  | leaf (m : Mark)
  | branch (axis : Axis) (left right : Tree)

def check : Tree → Box → Bool
  | .leaf m,box => pass box m
  | .branch a l r,box => check l (splitBox box a true) && check r (splitBox box a false)

structure Point where
  a : ℝ
  t : ℝ
  l : ℝ
  z : ℝ

def encloses (I : Interval) (v : ℝ) := (I.lo:ℝ) ≤ (S:ℝ)*v ∧ (S:ℝ)*v ≤ (I.hi:ℝ)
def inside (B : Box) (x : Point) := encloses B.a x.a ∧ encloses B.t x.t ∧
  encloses B.l x.l ∧ encloses B.z x.z

theorem split_covers (B : Box) (axis : Axis) (x : Point) (hx : inside B x) :
    inside (splitBox B axis true) x ∨ inside (splitBox B axis false) x := by
  rcases hx with ⟨ha,ht,hl,hz⟩
  cases axis <;> simp only [splitBox,intervalOf,replace,if_true,if_false,inside,encloses] at *
  all_goals first
    | rcases le_total ((S:ℝ)*x.a) (↑((B.a.lo+B.a.hi)/2):ℝ) with h|h <;> tauto
    | rcases le_total ((S:ℝ)*x.t) (↑((B.t.lo+B.t.hi)/2):ℝ) with h|h <;> tauto
    | rcases le_total ((S:ℝ)*x.l) (↑((B.l.lo+B.l.hi)/2):ℝ) with h|h <;> tauto
    | rcases le_total ((S:ℝ)*x.z) (↑((B.z.lo+B.z.hi)/2):ℝ) with h|h <;> tauto

/-- A passing reflected tree covers every real profile in the root box by a
passing integer predicate. Shared cut faces are retained in both children. -/
theorem sound_partition (tree : Tree) (B : Box) (x : Point) (hc : check tree B=true)
    (hx : inside B x) : ∃ b m, inside b x ∧ pass b m=true := by
  induction tree generalizing B with
  | leaf m => exact ⟨B,m,hx,hc⟩
  | branch a l r hl hr =>
    obtain ⟨hL,hR⟩ := Bool.and_eq_true_iff.mp hc
    rcases split_covers B a x hx with h|h
    · exact hl _ hL h
    · exact hr _ hR h

theorem outer_contains (x : Point) (ha : 1/3≤x.a ∧ x.a≤2/3)
    (ht : 0≤x.t ∧ x.t≤2/3) (hl : 0≤x.l ∧ x.l≤1) (hz : 0≤x.z ∧ x.z≤1) :
    inside outer x := by
  norm_num [inside,encloses,outer,S]
  rcases ha with ⟨ha₀,ha₁⟩
  rcases ht with ⟨ht₀,ht₁⟩
  rcases hl with ⟨hl₀,hl₁⟩
  rcases hz with ⟨hz₀,hz₁⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨ht₀,by linarith⟩,⟨hl₀,hl₁⟩,hz₀,hz₁⟩

end VolumePaper.PairEnd.Cover

