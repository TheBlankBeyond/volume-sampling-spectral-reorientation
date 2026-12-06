import VolumePaper.PairEndIntervals

namespace VolumePaper.PairEnd.Cover

inductive Term
  | coord (a : Axis)
  | e0 | e
  | num (i : ℤ)
  | plus (a b : Term) | minus (a b : Term) | times (a b : Term)
  | maximum (a b : Term) | minimum (a b : Term)
  | over (a : Term) (n : ℕ) (hn : 0<n := by decide)

instance : Add Term := ⟨Term.plus⟩
instance : Sub Term := ⟨Term.minus⟩
instance : Mul Term := ⟨Term.times⟩
instance (n : ℕ) : OfNat Term n := ⟨.num n⟩

def enc (B : Box) (e0 e : Interval) : Term → Interval
  | .coord a => intervalOf B a
  | .num i => constI i
  | .e0 => e0 | .e => e
  | .plus a b => addI (enc B e0 e a) (enc B e0 e b)
  | .minus a b => subI (enc B e0 e a) (enc B e0 e b)
  | .times a b => mulI (enc B e0 e a) (enc B e0 e b)
  | .maximum a b => maxI (enc B e0 e a) (enc B e0 e b)
  | .minimum a b => minI (enc B e0 e a) (enc B e0 e b)
  | .over a q _ => divNatI (enc B e0 e a) q

noncomputable def ev (x : Point) (e0 e : ℝ) : Term → ℝ
  | .coord .a => x.a | .coord .t => x.t | .coord .l => x.l | .coord .z => x.z
  | .num i => i
  | .e0 => e0 | .e => e
  | .plus a b => ev x e0 e a+ev x e0 e b
  | .minus a b => ev x e0 e a-ev x e0 e b
  | .times a b => ev x e0 e a*ev x e0 e b
  | .maximum a b => max (ev x e0 e a) (ev x e0 e b)
  | .minimum a b => min (ev x e0 e a) (ev x e0 e b)
  | .over a q _ => ev x e0 e a/q

theorem term_sound (B : Box) (x : Point) (hx : inside B x)
    (E₀ E : Interval) (e₀ e : ℝ) (h₀ : Holds E₀ e₀) (h : Holds E e) (f : Term) :
    Holds (enc B E₀ E f) (ev x e₀ e f) := by
  induction f with
  | coord u =>
    cases u
    · exact (holds_iff ..).2 hx.1
    · exact (holds_iff ..).2 hx.2.1
    · exact (holds_iff ..).2 hx.2.2.1
    · exact (holds_iff ..).2 hx.2.2.2
  | e0 => exact h₀
  | e => exact h
  | num i => exact holds_const i
  | plus a b ih jh => exact ih.add jh
  | minus a b ih jh => exact ih.sub jh
  | times a b ih jh => exact ih.mul jh
  | maximum a b ih jh => exact ih.max jh
  | minimum a b ih jh => exact ih.min jh
  | over a q hq ih => exact ih.divNat hq

def A : Term := .coord .a
def T : Term := .coord .t
def Z : Term := .coord .z
def L : Term := .coord .l
def Core : Term := 1-T
def Rest : Term := .maximum 0 (Core-A)
def Beta : Term := (Rest*(1+L)).over 2
def Gamma : Term := (Rest*(1-L)).over 2
def W : Term := T*Z
def R : Term := T*(1-Z)
def Q : Term := .minimum Gamma W
def Small : Term := .maximum 0 (T-Z*Q)
def Ebase : Term := A*Rest+Beta*Gamma
def Ecap : Term := (Core*Core).over 3
def E₁ : Term := (1-A*A-Beta*Beta-Gamma*Gamma-W*Q).over 2
def E₂ : Term := (1-A*Core-W*Q).over 2
def E₃ : Term := .e0+Core*T+(T*Small).over 2

def scratch (B : Box) : Interval × Interval := Id.run do
  let E := enc B (constI 0) (constI 0)
  let e0 := intersectI (E Ebase) ⟨0,(E Ecap).hi⟩
  let E' := enc B e0 (constI 0)
  let e := ⟨max (max 0 (E' E₁).lo) (max (E' E₂).lo (E' E₃).lo),S⟩
  return (e0,e)

structure Profile (x : Point) (e : ℝ) : Prop where
  nonnegE : 0≤e
  upperE : e≤1
  nonnegCorePairs : 0≤ev x 0 0 Ebase
  corePairsCap : ev x 0 0 Ebase ≤ ev x 0 0 Ecap
  moment₁ : ev x (ev x 0 0 Ebase) 0 E₁ ≤ e
  moment₂ : ev x (ev x 0 0 Ebase) 0 E₂ ≤ e
  moment₃ : ev x (ev x 0 0 Ebase) 0 E₃ ≤ e

theorem scratch_sound {B : Box} {x : Point} (hx : inside B x) (e : ℝ) (h : Profile x e) :
    Holds (scratch B).1 (ev x 0 0 Ebase) ∧ Holds (scratch B).2 e := by
  let E := enc B (constI 0) (constI 0)
  have hz : Holds (constI 0) 0 := by simpa using holds_const 0
  have bound (f : Term) : Holds (E f) (ev x 0 0 f) :=
    term_sound B x hx _ _ 0 0 hz hz f
  have h₀ : Holds (scratch B).1 (ev x 0 0 Ebase) := by
    apply (bound Ebase).inter
    exact ⟨by simpa using h.nonnegCorePairs,h.corePairsCap.trans (bound Ecap).2⟩
  refine ⟨h₀,?_,?_⟩
  · have h' (f : Term) := (term_sound B x hx (scratch B).1 (constI 0) _ 0 h₀ hz f).1
    change val (max (max 0 _) (max _ _)) ≤ e
    simp only [val_max,val_zero,max_le_iff]
    exact ⟨⟨h.nonnegE,(h' E₁).trans h.moment₁⟩,(h' E₂).trans h.moment₂,(h' E₃).trans h.moment₃⟩
  · change e≤val S
    simpa using h.upperE

def dTerm (i : ℕ) : Term := (Term.num i).over 16
def pTerm (d : Term) : Term := 1-d*W
def gTerm (d : Term) : Term := Core+pTerm d*R
def crossTerm (d : Term) : Term :=
  let p := pTerm d
  let g := gTerm d
  let k₁ := 3*((Core*p)*g)-3*(Term.e0*(d+p*(1+d*R)))
  let k₂ := (p*Core)*(3*g-2)-(p*p)*R
  k₁*Z+k₂*(1-Z)+(3*((Small*p)*g)).over 2
def diagonalTerm : Term := 3*Term.e-1
def isolatedTerm : Term := 3*Term.e-2*(1-A)
def sameTerm (d : Term) : Term := Term.e*(pTerm d*R+3*A)-4*(A*R)
def secTerm (d : Term) : Term := 3*(Term.e*d)-(1+d*R)
def mixedTerm (d : Term) : Term :=
  let p := pTerm d
  3*(Term.e*(p*(1+d*R)+d*(3*A+p*R)))-2*((3*A+p*R)*(1+d*R))

def positive (B : Box) (f : Term) : Bool :=
  let v := scratch B
  decide (0<(enc B v.1 v.2 f).lo)

def semanticPass (B : Box) : Mark → Bool
  | .empty => positive B (A-Core) || positive B (Beta-A)
  | .diagonal => positive B diagonalTerm
  | .isolated => positive B isolatedTerm
  | .block i =>
    let d := dTerm i
    decide (16≤i ∧ i≤64) && positive B (pTerm d) && positive B (crossTerm d) &&
      positive B (sameTerm d) && positive B (secTerm d) && positive B (mixedTerm d)

theorem positive_sound {B : Box} {x : Point} (hx : inside B x) {e : ℝ} (he : Profile x e)
    (f : Term) (hf : positive B f=true) : 0 < ev x (ev x 0 0 Ebase) e f := by
  let E := scratch B
  obtain ⟨h₁,h₂⟩ := scratch_sound hx e he
  have h := (term_sound B x hx E.1 E.2 _ e h₁ h₂ f).1
  have hp : 0 < (enc B E.1 E.2 f).lo := of_decide_eq_true hf
  have hh : 0 < val (enc B E.1 E.2 f).lo :=
    div_pos (by exact_mod_cast hp) (by norm_num [S])
  exact hh.trans_le h

def checkSemantic : Tree → Box → Bool
  | .leaf m,B => semanticPass B m
  | .branch axis l r,B => checkSemantic l (splitBox B axis true) &&
      checkSemantic r (splitBox B axis false)

theorem semantic_partition (tree : Tree) (B : Box) (x : Point)
    (hc : checkSemantic tree B=true) (hx : inside B x) :
    ∃ b m, inside b x ∧ semanticPass b m=true := by
  induction tree generalizing B with
  | leaf m => exact ⟨B,m,hx,hc⟩
  | branch axis l r hl hr =>
    obtain ⟨hL,hR⟩ := Bool.and_eq_true_iff.mp hc
    rcases split_covers B axis x hx with h|h
    · exact hl _ hL h
    · exact hr _ hR h

end VolumePaper.PairEnd.Cover

