import VolumePaper.PairEndPlanarCollapse
import Mathlib.Tactic.FinCases

namespace VolumePaper.PairEnd.FiveFrameLocal
open Finset
open scoped BigOperators Classical
noncomputable section

/-- Rows zero and one are the fixed pivot identity. The six coordinates
are grouped in pairs for rows two, three and four. -/
def chartRows (x : Fin 6→ℝ) : Fin 5→ℝ×ℝ :=
  ![(1,0),(0,1),(x 0,x 1),(x 2,x 3),(x 4,x 5)]

def edges : Fin 10→Fin 5×Fin 5 :=
  ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def w (x : Fin 6→ℝ) (e : Fin 10) : ℝ :=
  let i := chartRows x (edges e).1
  let j := chartRows x (edges e).2
  (i.1*j.2-i.2*j.1)^2

def adjacent (e f : Fin 10) : Bool :=
  e != f && ((edges e).1==(edges f).1 || (edges e).1==(edges f).2 ||
            (edges e).2==(edges f).1 || (edges e).2==(edges f).2)

def denominator (x : Fin 6→ℝ) (e : Fin 10) :=
  2*w x e+∑ f,if adjacent e f then w x f else 0

def merit (a : ℝ) (x : Fin 6→ℝ) (e : Fin 10) :=
  w x e-(2-a^2)/8*denominator x e

def center (a : ℝ) : Fin 6→ℝ := ![1,0,1,a,1,a]

def flipSign (b : Bool) : ℝ := if b then -1 else 1

/-- The marker templates of the five-row chart. The distinguished row is
the nonpivot row whose canonical coordinates are (1,0). True selects
the negative sign. -/
def template (a : ℝ) (j : Fin 3) (swap common axis : Bool) (i : Fin 6) : ℝ :=
  let special := i.val/2=j.val
  let b := if special then 0 else a
  if swap then
    if i.val%2=0 then b else flipSign (if special then axis else common)
  else
    if i.val%2=0 then 1 else flipSign common*b

def chartWeights (x : Fin 6→ℝ) : Fin 10→ℝ :=
  ![1,(x 1)^2,(x 3)^2,(x 5)^2,(x 0)^2,(x 2)^2,(x 4)^2,
    (x 0*x 3-x 1*x 2)^2,(x 0*x 5-x 1*x 4)^2,(x 2*x 5-x 3*x 4)^2]

theorem w_chart (x : Fin 6→ℝ) (e : Fin 10) : w x e=chartWeights x e := by
  fin_cases e <;> simp [w,chartRows,edges,chartWeights] <;> ring

def denForm (v : Fin 10→ℝ) : Fin 10→ℝ := ![
  2*v 0+(v 1+(v 2+(v 3+(v 4+(v 5+(v 6+0)))))),
  2*v 1+(v 0+(v 2+(v 3+(v 4+(v 7+(v 8+0)))))),
  2*v 2+(v 0+(v 1+(v 3+(v 5+(v 7+(v 9+0)))))),
  2*v 3+(v 0+(v 1+(v 2+(v 6+(v 8+(v 9+0)))))),
  2*v 4+(v 0+(v 1+(v 5+(v 6+(v 7+(v 8+0)))))),
  2*v 5+(v 0+(v 2+(v 4+(v 6+(v 7+(v 9+0)))))),
  2*v 6+(v 0+(v 3+(v 4+(v 5+(v 8+(v 9+0)))))),
  2*v 7+(v 1+(v 2+(v 4+(v 5+(v 8+(v 9+0)))))),
  2*v 8+(v 1+(v 3+(v 4+(v 6+(v 7+(v 9+0)))))),
  2*v 9+(v 2+(v 3+(v 5+(v 6+(v 7+(v 8+0))))))]

theorem denominator_chart (x : Fin 6→ℝ) (e : Fin 10) : denominator x e=denForm (chartWeights x) e := by
  unfold denominator
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,w_chart]
  fin_cases e
  · change 2*chartWeights x 0+(0+(chartWeights x 1+(chartWeights x 2+(chartWeights x 3+(chartWeights x 4+(chartWeights x 5+(chartWeights x 6+(0+(0+(0+0))))))))))=2*chartWeights x 0+(chartWeights x 1+(chartWeights x 2+(chartWeights x 3+(chartWeights x 4+(chartWeights x 5+(chartWeights x 6+0))))))
    simp only [zero_add,add_zero]
  · change 2*chartWeights x 1+(chartWeights x 0+(0+(chartWeights x 2+(chartWeights x 3+(chartWeights x 4+(0+(0+(chartWeights x 7+(chartWeights x 8+(0+0))))))))))=2*chartWeights x 1+(chartWeights x 0+(chartWeights x 2+(chartWeights x 3+(chartWeights x 4+(chartWeights x 7+(chartWeights x 8+0))))))
    simp only [zero_add,add_zero]
  · change 2*chartWeights x 2+(chartWeights x 0+(chartWeights x 1+(0+(chartWeights x 3+(0+(chartWeights x 5+(0+(chartWeights x 7+(0+(chartWeights x 9+0))))))))))=2*chartWeights x 2+(chartWeights x 0+(chartWeights x 1+(chartWeights x 3+(chartWeights x 5+(chartWeights x 7+(chartWeights x 9+0))))))
    simp only [zero_add,add_zero]
  · change 2*chartWeights x 3+(chartWeights x 0+(chartWeights x 1+(chartWeights x 2+(0+(0+(0+(chartWeights x 6+(0+(chartWeights x 8+(chartWeights x 9+0))))))))))=2*chartWeights x 3+(chartWeights x 0+(chartWeights x 1+(chartWeights x 2+(chartWeights x 6+(chartWeights x 8+(chartWeights x 9+0))))))
    simp only [zero_add,add_zero]
  · change 2*chartWeights x 4+(chartWeights x 0+(chartWeights x 1+(0+(0+(0+(chartWeights x 5+(chartWeights x 6+(chartWeights x 7+(chartWeights x 8+(0+0))))))))))=2*chartWeights x 4+(chartWeights x 0+(chartWeights x 1+(chartWeights x 5+(chartWeights x 6+(chartWeights x 7+(chartWeights x 8+0))))))
    simp only [zero_add,add_zero]
  · change 2*chartWeights x 5+(chartWeights x 0+(0+(chartWeights x 2+(0+(chartWeights x 4+(0+(chartWeights x 6+(chartWeights x 7+(0+(chartWeights x 9+0))))))))))=2*chartWeights x 5+(chartWeights x 0+(chartWeights x 2+(chartWeights x 4+(chartWeights x 6+(chartWeights x 7+(chartWeights x 9+0))))))
    simp only [zero_add,add_zero]
  · change 2*chartWeights x 6+(chartWeights x 0+(0+(0+(chartWeights x 3+(chartWeights x 4+(chartWeights x 5+(0+(0+(chartWeights x 8+(chartWeights x 9+0))))))))))=2*chartWeights x 6+(chartWeights x 0+(chartWeights x 3+(chartWeights x 4+(chartWeights x 5+(chartWeights x 8+(chartWeights x 9+0))))))
    simp only [zero_add,add_zero]
  · change 2*chartWeights x 7+(0+(chartWeights x 1+(chartWeights x 2+(0+(chartWeights x 4+(chartWeights x 5+(0+(0+(chartWeights x 8+(chartWeights x 9+0))))))))))=2*chartWeights x 7+(chartWeights x 1+(chartWeights x 2+(chartWeights x 4+(chartWeights x 5+(chartWeights x 8+(chartWeights x 9+0))))))
    simp only [zero_add,add_zero]
  · change 2*chartWeights x 8+(0+(chartWeights x 1+(0+(chartWeights x 3+(chartWeights x 4+(0+(chartWeights x 6+(chartWeights x 7+(0+(chartWeights x 9+0))))))))))=2*chartWeights x 8+(chartWeights x 1+(chartWeights x 3+(chartWeights x 4+(chartWeights x 6+(chartWeights x 7+(chartWeights x 9+0))))))
    simp only [zero_add,add_zero]
  · change 2*chartWeights x 9+(0+(0+(chartWeights x 2+(chartWeights x 3+(0+(chartWeights x 5+(chartWeights x 6+(chartWeights x 7+(chartWeights x 8+(0+0))))))))))=2*chartWeights x 9+(chartWeights x 2+(chartWeights x 3+(chartWeights x 5+(chartWeights x 6+(chartWeights x 7+(chartWeights x 8+0))))))
    simp only [zero_add,add_zero]

def weighted (c : List (ℕ×Fin 10)) (a : ℝ) (x : Fin 6→ℝ) : ℝ :=
  (c.map (fun m => (m.1:ℝ)*merit a x m.2)).sum

theorem weighted_nonpos (c : List (ℕ×Fin 10)) (a : ℝ) (x : Fin 6→ℝ)
    (h : ∀m∈c,merit a x m.2≤0) : weighted c a x≤0 := by
  induction c with
  | nil => simp [weighted]
  | cons m tail ih =>
    have first := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) m.1) (h m (by simp))
    have rest := ih (fun m hm => h m (by simp [hm]))
    simpa only [weighted,List.map_cons,List.sum_cons,add_zero] using add_le_add first rest

def centerParam (y : Fin 8→ℝ) := (883616+10*y 1)/1000000
def point (j : Fin 6) (s : ℝ) (y : Fin 8→ℝ) (i : Fin 6) :=
  center (centerParam y) i+(y 0/200)*(if i=j then s else y (i.natAdd 2))

theorem center_range {a : ℝ} (ap : 0<a) (eq : 2*a^4+a^2=2) :
    883606/1000000≤a ∧ a≤883626/1000000 := by
  constructor
  · by_contra! bad
    nlinarith only [eq,pow_le_pow_left₀ ap.le bad.le 4,pow_le_pow_left₀ ap.le bad.le 2]
  · by_contra! bad
    nlinarith only [eq,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤883626/1000000) bad.le 4,
      pow_le_pow_left₀ (by norm_num : (0:ℝ)≤883626/1000000) bad.le 2]

theorem weights_center (a : ℝ) : chartWeights (center a)=![1,0,a^2,a^2,1,1,1,a^2,a^2,0] := by
  funext i
  fin_cases i
  · change 1=1;ring
  · change 0^2=0;ring
  · change a^2=a^2;ring
  · change a^2=a^2;ring
  · change 1^2=1;ring
  · change 1^2=1;ring
  · change 1^2=1;ring
  · change (1*a-0*1)^2=a^2;ring
  · change (1*a-0*1)^2=a^2;ring
  · change (1*a-a*1)^2=0;ring

theorem center_merit {a : ℝ} (eq : 2*a^4+a^2=2) (e : Fin 10) (h₁ : e≠1) (h₉ : e≠9) :
    merit a (center a) e=0 := by
  rw [merit,w_chart,denominator_chart,weights_center]
  fin_cases e
  · change 1-(2-a^2)/8*(2*1+(0+(a^2+(a^2+(1+(1+(1+0)))))))=0
    nlinarith only [eq]
  · contradiction
  · change a^2-(2-a^2)/8*(2*a^2+(1+(0+(a^2+(1+(a^2+(0+0)))))))=0
    nlinarith only [eq]
  · change a^2-(2-a^2)/8*(2*a^2+(1+(0+(a^2+(1+(a^2+(0+0)))))))=0
    nlinarith only [eq]
  · change 1-(2-a^2)/8*(2*1+(1+(0+(1+(1+(a^2+(a^2+0)))))))=0
    nlinarith only [eq]
  · change 1-(2-a^2)/8*(2*1+(1+(a^2+(1+(1+(a^2+(0+0)))))))=0
    nlinarith only [eq]
  · change 1-(2-a^2)/8*(2*1+(1+(a^2+(1+(1+(a^2+(0+0)))))))=0
    nlinarith only [eq]
  · change a^2-(2-a^2)/8*(2*a^2+(0+(a^2+(1+(1+(a^2+(0+0)))))))=0
    nlinarith only [eq]
  · change a^2-(2-a^2)/8*(2*a^2+(0+(a^2+(1+(1+(a^2+(0+0)))))))=0
    nlinarith only [eq]
  · contradiction

theorem center_weighted {a : ℝ} (eq : 2*a^4+a^2=2) (c : List (ℕ×Fin 10))
    (active : ∀ m∈c,m.2≠1 ∧ m.2≠9) : weighted c a (center a)=0 := by
  induction c with
  | nil => simp [weighted]
  | cons m tail ih =>
    have M := active m (by simp)
    have rest := ih (fun m hm => active m (by simp [hm]))
    change (m.1:ℝ)*merit a (center a) m.2+weighted tail a (center a)=0
    rw [center_merit eq _ M.1 M.2,rest]; ring

theorem has_positive_of_weighted (c : List (ℕ×Fin 10)) (a : ℝ) (x : Fin 6→ℝ)
    (h : 0<weighted c a x) : ∃ e,0<merit a x e := by
  by_contra! all
  exact (not_lt_of_ge (weighted_nonpos c a x (fun m _ => all m.2))) h

/-- Every integer monomial of variables in the unit cube has absolute
value at most the absolute value of its coefficient. -/
abbrev Term := ℤ × List (Fin 8)
def termValue (y : Fin 8→ℝ) (m : Term) : ℝ := (m.1:ℝ)*(m.2.map y).prod
def polyValue (y : Fin 8→ℝ) (p : List Term) : ℝ := (p.map (termValue y)).sum
def coeffMass (p : List Term) : ℤ := (p.map (fun m => |m.1|)).sum

theorem term_abs (y : Fin 8→ℝ) (hy : ∀i,|y i|≤1) (m : Term) :
    |termValue y m|≤(|m.1|:ℤ) := by
  have all (l : List (Fin 8)) : |(l.map y).prod|≤1 := by
    induction l with
    | nil => simp
    | cons head tail ih =>
      simp only [List.map_cons,List.prod_cons,abs_mul]
      exact (mul_le_mul (hy head) ih (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  unfold termValue
  rw [abs_mul,Int.cast_abs]
  simpa using mul_le_mul_of_nonneg_left (all m.2) (abs_nonneg (m.1:ℝ))

theorem poly_lower (y : Fin 8→ℝ) (hy : ∀i,|y i|≤1) (p : List Term) :
    -(coeffMass p:ℝ)≤polyValue y p := by
  induction p with
  | nil => simp [coeffMass,polyValue]
  | cons m tail ih =>
    have h := (abs_le.mp (term_abs y hy m)).1
    simp only [polyValue,coeffMass,List.map_cons,List.sum_cons,Int.cast_add] at *
    linarith only [h,ih]

theorem certified_positive (y : Fin 8→ℝ) (hy : ∀i,|y i|≤1) (c : ℤ) (p : List Term)
    (h : coeffMass p<c) : 0<(c:ℝ)+polyValue y p := by
  have hc : (coeffMass p:ℝ)<(c:ℝ) := by exact_mod_cast h
  linarith only [poly_lower y hy p,hc]

end
end VolumePaper.PairEnd.FiveFrameLocal
