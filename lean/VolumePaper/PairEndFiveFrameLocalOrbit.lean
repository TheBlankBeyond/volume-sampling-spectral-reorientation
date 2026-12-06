import VolumePaper.PairEndFiveFrameLocal

namespace VolumePaper.PairEnd.FiveFrameLocal
open Finset
open scoped BigOperators Classical
noncomputable section

def coordRow (i : Fin 6) : Fin 3 := ⟨i.val/2,by omega⟩
def coordinate (g : Fin 3) (b : Bool) : Fin 6 := ⟨2*g.val+(if b then 1 else 0),by split_ifs <;> omega⟩
def second (i : Fin 6) : Bool := i.val%2==1
def otherRow (j r : Fin 3) : Fin 3 := if r=0 then j else if r=j then 0 else r
def sourceIndex (j : Fin 3) (swap : Bool) (i : Fin 6) :=
  coordinate (otherRow j (coordRow i)) ((second i).xor swap)
def sourceSign (j : Fin 3) (swap common axis : Bool) (i : Fin 6) : Bool :=
  if swap then
    (if otherRow j (coordRow i)=j then axis else common).xor (second i && common)
  else second i && common
def canonicalize (j : Fin 3) (swap common axis : Bool) (x : Fin 6→ℝ) (i : Fin 6) :=
  flipSign (sourceSign j swap common axis i)*x (sourceIndex j swap i)

theorem canonicalize_template (a : ℝ) (j : Fin 3) (swap common axis : Bool) :
    canonicalize j swap common axis (template a j swap common axis)=center a := by
  funext i
  fin_cases j <;> cases swap <;> cases common <;> cases axis <;> fin_cases i <;>
    first | change (1:ℝ)*1=1;ring | change (-1:ℝ)*(-1)=1;ring |
          change (1:ℝ)*0=0;ring | change (-1:ℝ)*0=0;ring |
          change (1:ℝ)*(1*a)=a;ring | change (-1:ℝ)*(-1*a)=a;ring |
          change (1:ℝ)*a=a;ring | change (1:ℝ)*(1*0)=0;ring | change (-1:ℝ)*(-1*0)=0;ring

theorem canonicalize_near (a : ℝ) (j : Fin 3) (swap common axis : Bool) (x : Fin 6→ℝ)
    (near : ∀i,|x i-template a j swap common axis i|≤1/200) (i : Fin 6) :
    |canonicalize j swap common axis x i-center a i|≤1/200 := by
  rw [←canonicalize_template a j swap common axis]
  unfold canonicalize
  rw [←mul_sub,abs_mul]
  have s (b : Bool) : |flipSign b|=1 := by cases b <;> norm_num [flipSign]
  rw [s,one_mul]
  exact near _

def rowImage (j : Fin 3) (swap : Bool) : Fin 5→Fin 5 :=
  ![if swap then 1 else 0,if swap then 0 else 1,
    (otherRow j 0).natAdd 2,(otherRow j 1).natAdd 2,(otherRow j 2).natAdd 2]

def indexOfEdge (i j : Fin 5) : Fin 10 :=
  if i=0 then ⟨j.val-1,by omega⟩
  else if i=1 then ⟨j.val+2,by omega⟩
  else if i=2 then ⟨j.val+4,by omega⟩
  else 9

def edgeImage (j : Fin 3) (swap : Bool) (e : Fin 10) : Fin 10 :=
  let h := rowImage j swap (edges e).1
  let k := rowImage j swap (edges e).2
  indexOfEdge (min h k) (max h k)

theorem edge_image_involutive (j : Fin 3) (swap : Bool) : Function.Involutive (edgeImage j swap) :=
  (show ∀j b e,edgeImage j b (edgeImage j b e)=e by decide) j swap

theorem adjacent_image (j : Fin 3) (swap : Bool) (e f : Fin 10) :
    adjacent (edgeImage j swap e) (edgeImage j swap f)=adjacent e f :=
  (show ∀j s e f,adjacent (edgeImage j s e) (edgeImage j s f)=adjacent e f by decide) j swap e f

end
end VolumePaper.PairEnd.FiveFrameLocal
