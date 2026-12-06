import VolumePaper.PairEndFiveWeakIntervals
import VolumePaper.PairEndTerminalOccupancyMixture

namespace VolumePaper.PairEnd.FiveWeak
open Finset VolumePaper.PairEnd.Cover
open scoped Classical BigOperators
noncomputable section

def starZ : ℝ := (Real.sqrt 17-1)/6
def starI : I := ⟨5205176042,5205176045⟩
theorem star_holds : Holds starI starZ := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤17)
  have pos := Real.sqrt_nonneg 17
  norm_num [starI,starZ,Holds,Cover.val,S]
  constructor <;> nlinarith

structure Leaf where
  A : I
  B : I
  Z : I
  dir : Fin 3→ℤ
  coarse : Bool

def zeroI := constI 0
def oneI := constI 1
def tailI (W : Leaf) : Fin 3→I :=
  ![W.B,intersectI (subI (subI oneI W.A) W.B) ⟨0,W.B.hi⟩,zeroI]
def loadI (W : Leaf) (i : Fin 3) := addI W.A (tailI W i)
def cubicI (W : Leaf) (z : ℤ) :=
  let e : I := ⟨z,z⟩
  let t := loadI W
  subI (mulI (squareI e) (addI (addI e oneI) (mulNatI 2 W.A)))
    (mulNatI 4 (mulI (mulI (t 0) (t 1)) (t 2)))

def weightDen (W : Leaf) (i : Fin 3) := addI W.Z (mulNatI 2 (loadI W i))
def ratioDen (W : Leaf) (i : Fin 3) :=
  let d := weightDen W
  let j := i.succAbove 0
  let k := i.succAbove 1
  addI (addI oneI (mulI (d i) (invI (d j)))) (mulI (d i) (invI (d k)))
def weightI (W : Leaf) (i : Fin 3) := invI (ratioDen W i)
def sumI (x : Fin 3→I) := addI (addI (x 0) (x 1)) (x 2)
def direction (W : Leaf) (i : Fin 3) : ℝ := W.dir i
def meanI (W : Leaf) := sumI (fun i => mulI (weightI W i) (constI (W.dir i)))
def varianceI (W : Leaf) :=
  let s := weightI W
  let p (i j : Fin 3) := mulI (mulI (s i) (s j)) (constI ((W.dir i-W.dir j)^2))
  addI (addI (p 0 1) (p 0 2)) (p 1 2)
def diagonalI (W : Leaf) (l : Fin 3) :=
  let T := tailI W
  let s := weightI W
  let numerator := addI (mulI W.A (squareI (subI (meanI W) (constI (W.dir l)))))
    (sumI fun i => mulI (mulI (T i) (s i)) (constI ((W.dir i-W.dir l)^2)))
  mulI numerator (invI (varianceI W))
def determinantI (W : Leaf) (l : Fin 3) :=
  let i := l.succAbove 0
  let j := l.succAbove 1
  let s := weightI W
  let t := tailI W
  mulI (addI (mulI (t i) (t j)) (mulI W.A (addI (mulI (s i) (t j)) (mulI (s j) (t i))))) (invI (s l))

def tailMomentI (W : Leaf) :=
  let F := tailI W 1
  let u := divNatI (subI oneI (addI (addI (squareI W.A) (squareI W.B)) (squareI F))) 2
  intersectI u ⟨0,(S+2)/3⟩

def fixedI (W : Leaf) := mulNatI 21 (maxI zeroI (subI W.Z starI))
def savingI (W : Leaf) :=
  let denom := addI (addI oneI (divNatI (constI 2) 21)) (divNatI oneI 882)
  mulI (mulI (addI (constI 2) starI) (subI oneI (tailMomentI W))) (invI denom)

def gammaI (W : Leaf) (l : Fin 3) (h : Bool) :=
  let eta := addI oneI W.Z
  if W.coarse then mulI (addI eta W.A) eta
  else subI (mulI (addI eta W.A) (if h then eta else diagonalI W l))
    (mulNatI (if h then 2 else 1) (determinantI W l))

def endpointPass (W : Leaf) (l : Fin 3) (h : Bool) : Bool :=
  (gammaI W l h).hi ≤ (addI (fixedI W) (mulNatI (if h then 2 else 1) (savingI W))).lo

def good (W : Leaf) : Bool :=
  decide (0≤W.Z.hi ∧ (W.Z.lo≤starI.lo ∨ (cubicI W W.Z.lo).hi≤0) ∧
    ((divNatI (addI oneI (mulNatI 2 W.A)) 3).hi≤W.Z.hi ∨ 0≤(cubicI W W.Z.hi).lo) ∧
    (∀i,0<(weightDen W i).lo ∧ 0<(ratioDen W i).lo ∧ 0<(weightI W i).lo) ∧ 0<(varianceI W).lo ∧
    ∀i h,endpointPass W i h=true)

end
end VolumePaper.PairEnd.FiveWeak
