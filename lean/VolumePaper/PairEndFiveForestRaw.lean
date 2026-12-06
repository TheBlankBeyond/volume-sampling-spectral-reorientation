import VolumePaper.PairEndFiveForestRawSlots
import VolumePaper.PairEndFiveTemplateFastBatch
import VolumePaper.PairEndFiveGroupedAnalyticRawRows

namespace VolumePaper.PairEnd.FiveSpectral.ForestRaw
open FiveGroupedAnalytic FiveGroupedAnalytic.Raw

deriving instance DecidableEq for Raw.Interval, Raw.Box

def clip (B : Box) : Box :=
  let I := min (min B.a.hi B.b.hi) (S-B.j.lo-B.f.lo)
  let J := min (min B.j.hi I) (S-B.a.lo-B.f.lo)
  let K := min (min B.f.hi J) (S-B.a.lo-B.j.lo)
  let A := max (max B.a.lo B.j.lo) (max B.f.lo (S-2*J))
  let b := max (max B.j.lo B.f.lo) ((S-I)/2)
  let f := max B.f.lo (S-I-J)
  ⟨B.b,B.h,⟨A,I⟩,⟨b,J⟩,⟨f,K⟩⟩

inductive Coord | b | h | a | j | f

def axis (B : Box) : Coord→Interval
  | .b => B.b | .h => B.h | .a => B.a | .j => B.j | .f => B.f

def replace (B : Box) : Coord→Interval→Box
  | .b => fun v => {B with b:=v}
  | .h => fun v => {B with h:=v}
  | .a => fun v => {B with a:=v}
  | .j => fun v => {B with j:=v}
  | .f => fun v => {B with f:=v}

def mid (I : Interval) : ℤ := (I.lo+I.hi)/2

def left (B : Box) (i : Coord) : Box :=
  replace B i ⟨(axis B i).lo,mid (axis B i)⟩

def right (B : Box) (i : Coord) : Box :=
  replace B i ⟨mid (axis B i),(axis B i).hi⟩

def infeasible (B : Box) : Bool := decide (B.a.hi<B.a.lo ∨ B.j.hi<B.j.lo ∨ B.f.hi<B.f.lo)

def prefixRat (b H a : ℚ) : ℚ := 1-a+3*b*a/(b+a*(1+H))

def prefixCheck (B : Box) (K : ℤ) : Bool :=
  decide (0<q B.b.lo ∧ 0≤q B.a.lo ∧
    q K≤min (prefixRat (q B.b.lo) (q B.h.hi) (q B.a.lo))
      (prefixRat (q B.b.lo) (q B.h.hi) (q B.a.hi)))

def fourMeanRat (a b c d : ℚ) : ℚ :=
  3*(a*b*c+a*b*d+a*c*d+b*c*d)/(a*b+a*c+a*d+b*c+b*d+c*d)

def fourCheck (B : Box) (K : ℤ) : Bool :=
  decide (0<q B.b.lo ∧ 0<q B.h.hi ∧ 0≤q B.a.lo ∧ 0≤q B.j.lo ∧
    q K≤q B.f.lo+(872677/1000000)*fourMeanRat (q B.b.lo/q B.h.hi) (q B.b.lo)
      (q B.a.lo) (q B.j.lo))

def soulesScore (B : Box) : ℤ :=
  let H := B.h.hi
  let b := B.b.lo
  let C := B.b.hi
  let I := B.a.hi
  let d := rd (S+2*b-mu I I)
    (mu (S+2*C) (S+2*C)-md B.a.lo B.a.lo)
  S+rd (b-mu H I) (2*b+H)+
    md (md (max 0 (b-I)) d)
      (rd S (S+mu H (S+ru S b)))

def tiltScores (B : Box) (t i : ℤ) : ℤ×ℤ :=
  let theta := i*S/40
  let Q := S-theta+mu theta B.h.hi
  (2*rd (B.b.lo+md Q t) (B.b.lo+Q),
    rd B.b.lo (theta+mu (S-theta) B.h.hi)+max 0 (S-B.a.hi-B.j.hi))

def domainP (B : Box) := 100000000≤B.b.lo ∧ B.b.hi≤54*S ∧ 0≤B.h.lo ∧ B.h.hi≤S ∧ 0≤B.a.lo ∧ B.a.hi≤S ∧ 0≤B.j.lo ∧ B.j.hi≤S
instance (B : Box) : Decidable (domainP B) := by unfold domainP;infer_instance
inductive Mark
  | prefix (K : ℤ)
  | four (K : ℤ)
  | soules (K : ℤ)
  | deleteA (K t : ℤ)
  | deleteR
  | tiltA (K t i : ℤ)
  | tiltR (i : ℤ)

def checkedTarget (B : Box) (third : Bool) (K : ℤ) := IntegerTarget.capCheck B third 7561552812809 9000000000000 K
def relativeCorrRat (B : Box) (third : Bool) : ℚ :=
  let c := q B.b.hi
  let L := q B.h.lo*(1+lowerMomentRat B third/c)/(1+c)
  (1+2*L/3)/(1+L)

def relativeGainRat (B : Box) (third : Bool) (i : ℤ) : ℚ :=
  let θ := (i:ℚ)/40
  let H := 1-θ+θ*q B.h.hi
  let a := q B.b.lo
  let c := q B.b.hi
  let U := (momentsRat B third).1
  1+(1-H)*(1-U)*min (a/((a+H)*(a+U))) (c/((c+H)*(c+U)))

def relativeLostRat (B : Box) (i : ℤ) : ℚ :=
  let θ := (i:ℚ)/40
  q B.b.lo/(θ+(1-θ)*q B.h.hi)+max 0 (1-q B.a.hi-q B.j.hi)

def analyticCheck (B : Box) (third : Bool) : Mark→Bool
  | .prefix K => checkedTarget B third K && prefixCheck B K
  | .four K => checkedTarget B third K && fourCheck B K
  | .soules K => checkedTarget B third K &&
      decide (domainP B ∧ K≤soulesScore B)
  | .deleteA K t => checkedTarget B third K &&
      decide (domainP B ∧ q t≤lowerMomentRat B third ∧
        K≤2*rd (B.b.lo+t) (B.b.lo+S))
  | .deleteR => decide (0≤B.h.lo ∧ 3*(7561552812809/9000000000000 : ℚ)*relativeCorrRat B third≤2)
  | .tiltA K t i => checkedTarget B third K &&
      decide (domainP B ∧ q t≤lowerMomentRat B third ∧
        0 ≤ i ∧ i≤40 ∧ K≤min (tiltScores B t i).1 (tiltScores B t i).2)
  | .tiltR i => decide (0≤B.h.lo ∧ 0 ≤ i ∧ i≤40 ∧
      0<q B.b.lo ∧ q B.h.hi≤1 ∧
      (7561552812809/9000000000000 : ℚ)*relativeMeanRat B third≤relativeLostRat B i ∧
      3*(7561552812809/9000000000000 : ℚ)*relativeCorrRat B third≤2*relativeGainRat B third i)

def basic (B : Box) (third : Bool) (m : Mark) : Bool := decide (0≤B.h.lo) && analyticCheck B third m
def fixed (B : Box) (third : Bool) (s : Slot) (K : ℤ) : Bool :=
  decide (0≤B.h.lo) && checkedTarget B third K && coreTest B (slotData s) K

inductive Group
| templateList (t : FiveTemplateFast.Batch) (ok : FiveTemplateFast.batchOK t=true)
| groupedList (g : RawSelected.Batch) (ok : RawSelected.batchOK g=true)
export Group (templateList groupedList)

def Group.rows : Group→List Raw.Box
  | .templateList t _=>t.rows
  | .groupedList g _=>g.rows.map (·.B)
def lookup (L : Group) (i : ℕ) (B : Box) : Bool :=
  match L.rows[i]? with
  | some r=>decide (r=B)
  | none=>false

inductive Plan
| empty
| known (L : Group) (i : ℕ)
| analytic (actual : Box) (third : Bool) (m : Mark)
| fixed (actual : Box) (third : Bool) (e : Slot) (K : ℤ)
| binary (axis : Coord) (l r : Plan)
| reset (actual : Box) (rest : Plan)

def check (B : Box) : Plan→Bool
  | .empty => infeasible (clip B)
  | .known L i => lookup L i (clip B)
  | .analytic actual third m => decide (clip B=actual) && basic actual third m
  | .fixed actual third s K => decide (clip B=actual) && fixed actual third s K
  | .binary i l r => check (left (clip B) i) l && check (right (clip B) i) r
  | .reset actual rest => decide (B=actual) && check actual rest

end VolumePaper.PairEnd.FiveSpectral.ForestRaw

