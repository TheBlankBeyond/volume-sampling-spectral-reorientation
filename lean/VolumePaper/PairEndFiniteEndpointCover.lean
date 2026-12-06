import Mathlib.Data.Rat.Cast.Order

namespace VolumePaper.PairEnd.FiniteEndpoint

structure Box where
  a0 : ℚ
  a1 : ℚ
  j0 : ℚ
  j1 : ℚ
deriving DecidableEq

inductive Tree
  | empty
  | leaf (rootLower : ℚ)
  | splitA (mid : ℚ) (left right : Tree)
  | splitJ (mid : ℚ) (left right : Tree)

def clip (m : ℕ) (b : Box) : Box :=
  {b with j0:=max b.j0 ((1-b.a1)/(m-1:ℚ)), j1:=min (min b.j1 b.a1) (1-b.a0)}

def initial (m : ℕ) : Box := ⟨1/(m:ℚ),1,0,1⟩
def binCount (m : ℕ) : ℕ := (m+1)/3
def target (m : ℕ) : ℚ :=
  let M : ℚ := 3*(binCount m:ℚ)+1
  (4*M+2)/(3*M)

structure Bounds where
  g : ℚ
  bottom : ℚ
  top : ℚ
  weight : ℚ
  product : ℚ
  etaLo : ℚ
  etaHi : ℚ
  u : ℚ

def bounds (m : ℕ) (b : Box) (z : ℚ) : Bounds :=
  let p : ℚ := binCount m
  let g := max (max 0 ((1-b.a1-2*b.j1)/3)) (1-b.a1-2*p*b.j1)
  let top := min (min 1 (b.a1+p*b.j1)) (b.a1+(1-b.a0+2*b.j1)/3)
  let bottom := b.a0+g
  let weight := max (3*bottom) (1+2*b.a0)
  let yl := max bottom (weight-2*top)
  let yh := min top (weight-2*bottom)
  let rem := max 0 (1-b.a1-b.j1)
  let u := min ((1-min 1 (b.a0^2+b.j0^2+rem^2/(m-2:ℚ)))/2) (((m:ℚ)-1)/(2*m))
  ⟨g,bottom,top,weight,yl*yh*(weight-yl-yh),max (target m) (1+z),1+(1+2*b.a1)/3,u⟩

def budget (m : ℕ) (R : ℚ) (b : Box) (a : Bounds) (h : ℚ) : Prop :=
  let θ := (3+h)*a.etaHi/4-(1-h)*a.g/2
  let loss := (a.etaHi+b.a1)*θ-(1+h)*a.g*(a.etaLo-a.g)
  let fixed := R*(a.etaLo-target m)
  let saving := (1+target m)*(1+h)*(1-a.u)/(1+2/R+1/(2*R^2))
  loss≤fixed+saving

instance (m : ℕ) (R : ℚ) (b : Box) (a : Bounds) (h : ℚ) : Decidable (budget m R b a h) := by
  unfold budget
  infer_instance

def pass (m : ℕ) (R : ℚ) (b : Box) (z : ℚ) : Bool :=
  let a := bounds m b z
  decide (0≤b.a0 ∧ 0≤b.j0 ∧ 1/3≤z ∧ (z=1/3 ∨ z^2*(z+1+2*b.a1)≤4*a.product) ∧
    budget m R b a 0 ∧ budget m R b a 1)

def check (m : ℕ) (R : ℚ) : Tree → Box → Bool
  | .empty,B => let b:=clip m B; decide (b.j1<b.j0 ∨ b.a1<b.a0)
  | .leaf z,B => pass m R (clip m B) z
  | .splitA mid l r,B =>
    let b:=clip m B
    check m R l {b with a1:=mid} && check m R r {b with a0:=mid}
  | .splitJ mid l r,B =>
    let b:=clip m B
    check m R l {b with j1:=mid} && check m R r {b with j0:=mid}

end VolumePaper.PairEnd.FiniteEndpoint
