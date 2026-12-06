import VolumePaper.PairEndFiveRatioForest

namespace VolumePaper.PairEnd.FiveSpectral.CoreFast
open Matrix Finset VolumePaper.Model
open scoped BigOperators

structure Coeff where
  n : ℤ
  cA : ℤ
  cU : ℤ
  cZ : ℤ
  eA : ℤ
  eU : ℤ
  eZ : ℤ
  dUZ : ℤ
  dAZ : ℤ
  dAU : ℤ
deriving DecidableEq

def coeff (T : Matrix (Fin 3) (Fin 3) ℤ) (l : Fin 3) : Coeff :=
  let i := l.succAbove 0
  let j := l.succAbove 1
  let w (k : Fin 3) := T k 0
  let p (k : Fin 3) := T k 1
  let v (k : Fin 3) := T k 2
  let W := columnSquareNorm T 0
  let P := columnSquareNorm T 1
  let N := columnSquareNorm T 2
  ⟨N*(coreMinor T l)^2,W*(p j*v i-p i*v j)^2,W*N*p j^2,W*N*p i^2,
    P*(w i*v j-w j*v i)^2,P*N*w j^2,P*N*w i^2,W*P*N,W*P*v i^2,W*P*v j^2⟩

def eval (c : Coeff) (A u z : ℤ) : ℤ×ℤ×ℤ×ℤ :=
  (c.n,A*c.cA+u*c.cU+z*c.cZ,A*c.eA+u*c.eU+z*c.eZ,u*z*c.dUZ+A*z*c.dAZ+A*u*c.dAU)

theorem eval_eq (B : Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (l : Fin 3) :
    eval (coeff T l) B.a.lo (integralLoads B (l.succAbove 0)) (integralLoads B (l.succAbove 1))=
      coreScaledSums B T l := by
  dsimp only [eval,coeff,coreScaledSums]
  congr 1
  congr 1
  · ring
  · congr 1 <;> ring

def sign (B : Box) (c : Coeff) (u z K : ℤ) : Bool :=
  let (N,C,E,D) := eval c B.a.lo u z
  let b := B.b.lo
  let H := B.h.hi
  let I := B.a.hi
  let X := E*S+H*C
  let top := (C+E)*b*b*S-I*b*X+(b*(S+H)-2*I*H)*D
  let bot := N*b*b*S+b*X+H*D
  decide (0<bot ∧ (K-S)*bot≤top)

theorem sign_eq (B : Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (l : Fin 3) (K : ℤ) :
    sign B (coeff T l) (integralLoads B (l.succAbove 0)) (integralLoads B (l.succAbove 1)) K=
      integralCoreSign B T l K := by unfold sign integralCoreSign;rw [eval_eq]

structure Triple where
  a : Coeff
  b : Coeff
  c : Coeff
deriving DecidableEq

def static (T : Matrix (Fin 3) (Fin 3) ℤ) (t : Triple) : Prop :=
  (∀ j,0<columnSquareNorm T j) ∧
  (∀ j k : Fin 3,j≠k → ∑ i,T i j*T i k=0) ∧ (∀l,coreMinor T l≠0) ∧
  t=⟨coeff T 0,coeff T 1,coeff T 2⟩

instance (T : Matrix (Fin 3) (Fin 3) ℤ) (t : Triple) : Decidable (static T t) := by
  unfold static;infer_instance

def coreTest (B : Box) (t : Triple) (K : ℤ) : Bool :=
  decide (0<B.b.lo ∧ 0<B.h.hi ∧ B.h.hi≤S ∧ 0≤B.a.lo ∧ 0≤B.j.lo ∧ 0≤B.f.lo ∧
    B.a.hi≤B.b.lo ∧ K≤B.b.lo+B.f.lo) &&
  sign B t.a B.f.lo 0 K && sign B t.b B.j.lo 0 K && sign B t.c B.j.lo B.f.lo K

theorem coreTest_sound (B : Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (t : Triple)
    (hs : static T t) (K : ℤ) (h : coreTest B t K=true) : integralCoreCheck B T K=true := by
  obtain ⟨norm,orth,minor,rfl⟩ := hs
  simp only [coreTest,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  unfold integralCoreCheck
  rw [Bool.and_eq_true_iff,decide_eq_true_eq,decide_eq_true_eq]
  refine ⟨⟨norm,orth,minor,h.1.1.1⟩,fun l=>?_⟩
  rw [←sign_eq]
  fin_cases l
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

structure Entry where
  t : Triple
  i : ℕ
  ok : static (fixedCoreDeck[i]?.getD 0) t

def test (B : Box) (third : Bool) (e : Entry) (K : ℤ) : Bool :=
  decide (0≤B.h.lo) && checkedTarget B third K && coreTest B e.t K

theorem test_sound (B : Box) (third : Bool) (e : Entry) (K : ℤ) (h : test B third e K=true) :
    OriginalLower fiveDirectConstant B := by
  simp only [test,Bool.and_eq_true_iff] at h
  apply mark_sound B third (.core K e.i)
  exact Bool.and_eq_true_iff.mpr ⟨h.1.1,Bool.and_eq_true_iff.mpr ⟨h.1.2,coreTest_sound _ _ _ e.ok _ h.2⟩⟩

end VolumePaper.PairEnd.FiveSpectral.CoreFast
