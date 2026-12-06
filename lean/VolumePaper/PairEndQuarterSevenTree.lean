import VolumePaper.PairEndIntegerSevenChecker

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model

inductive CutPart where | mid | low | high deriving Inhabited, DecidableEq

def cutPoint (lo hi : ℤ) : CutPart→ℤ
  | .mid => (lo+hi)/2
  | .low => (3*lo+hi)/4
  | .high => (lo+3*hi)/4

def cutBase (B : Box) (t : CutPart) : Axis→Bool→Box
  | .b,true => {B with b1:=cutPoint B.b0 B.b1 t}
  | .b,false => {B with b0:=cutPoint B.b0 B.b1 t}
  | .h,true => {B with h1:=cutPoint B.h0 B.h1 t}
  | .h,false => {B with h0:=cutPoint B.h0 B.h1 t}
  | .a,true => {B with a1:=cutPoint B.a0 B.a1 t}
  | .a,false => {B with a0:=cutPoint B.a0 B.a1 t}
  | .j,true => {B with j1:=cutPoint B.j0 B.j1 t}
  | .j,false => {B with j0:=cutPoint B.j0 B.j1 t}

def cutChild (B : FiveBox) (t : CutPart) (ax : Option Axis) (side : Bool) : FiveBox :=
  match ax with
  | some a => {B with base := cutBase B.base t a side}
  | none => if side then {B with f1:=cutPoint B.f0 B.f1 t} else {B with f0:=cutPoint B.f0 B.f1 t}

theorem cut_domain {B : Box} {p : Point} (dom : boxDomain B) (inb : inside B p) (t : CutPart) (ax : Axis) (s : Bool) :
    boxDomain (cutBase B t ax s) := by
  have b : B.b0≤B.b1 := by exact_mod_cast inb.1.1.trans inb.1.2
  have h : B.h0≤B.h1 := by exact_mod_cast inb.2.1.1.trans inb.2.1.2
  have a : B.a0≤B.a1 := by exact_mod_cast inb.2.2.1.1.trans inb.2.2.1.2
  have j : B.j0≤B.j1 := by exact_mod_cast inb.2.2.2.1.trans inb.2.2.2.2
  cases t <;> cases ax <;> cases s <;> dsimp [boxDomain,cutBase,cutPoint] at * <;> omega

theorem cut_contains (B : Box) (t : CutPart) (ax : Axis) (p : Point) (inb : inside B p) :
    inside (cutBase B t ax true) p ∨ inside (cutBase B t ax false) p := by
  obtain ⟨hb,hh,ha,hj⟩ := inb
  cases ax <;> simp only [cutBase,inside,encl] at *
  all_goals first
    | rcases le_total ((S:ℝ)*p.b) (cutPoint B.b0 B.b1 t:ℝ) with h|h <;> tauto
    | rcases le_total ((S:ℝ)*p.h) (cutPoint B.h0 B.h1 t:ℝ) with h|h <;> tauto
    | rcases le_total ((S:ℝ)*p.a) (cutPoint B.a0 B.a1 t:ℝ) with h|h <;> tauto
    | rcases le_total ((S:ℝ)*p.j) (cutPoint B.j0 B.j1 t:ℝ) with h|h <;> tauto

inductive QuarterSevenTree where
  | leaf (t : SevenTree)
  | branch (ax : Option Axis) (frac : CutPart) (l r : QuarterSevenTree)

def QuarterSevenTree.empty := leaf .empty
def QuarterSevenTree.ordinary (k : Mark) := leaf (.ordinary k)
def QuarterSevenTree.water (k : Mark) := leaf (.water k)
def QuarterSevenTree.fixed (core : Matrix (Fin 3) (Fin 3) ℤ) := leaf (.fixed core)
def QuarterSevenTree.vertex (core : Matrix (Fin 3) (Fin 3) ℤ) := leaf (.vertex core)

def quarterCheck : QuarterSevenTree→FiveBox→Bool
  | .leaf t,B => integralSevenCheck t B
  | .branch ax frac l r,B =>
    let C := fiveClip 4 B
    quarterCheck l (cutChild C frac ax true) && quarterCheck r (cutChild C frac ax false)

theorem quarterCheck_branch (B : FiveBox) (ax : Option Axis) (frac : CutPart) (l r : QuarterSevenTree)
    (hl : quarterCheck l (cutChild (fiveClip 4 B) frac ax true)=true)
    (hr : quarterCheck r (cutChild (fiveClip 4 B) frac ax false)=true) :
    quarterCheck (.branch ax frac l r) B=true :=
  (@Bool.and_eq_true_iff (quarterCheck l (cutChild (fiveClip 4 B) frac ax true))
    (quarterCheck r (cutChild (fiveClip 4 B) frac ax false))).mpr ⟨hl,hr⟩

noncomputable section

theorem checked_quarter_seven_tree {r : ℕ} (size : r≤4) (round : roundedTailCount (r+3)≤7)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (tree : QuarterSevenTree) (B : FiveBox) (ok : quarterCheck tree B=true) (dom : boxDomain B.base)
    (inx : fiveInside B (spectralPoint v) (spectralTail v 2)) : 7/9+2/(9*(7:ℝ))<rho v 2 := by
  induction tree generalizing B with
  | leaf t =>
    exact checked_seven_tree size round v vp ord mass t B (integral_seven_checked t B ok) dom inx
  | branch ax frac l r' il ir =>
    let p := spectralPoint v
    let f := spectralTail v 2
    let c := fiveClip 4 B
    have box := five_clip_physical size v vp ord mass B inx
    have dm := five_clip_domain 4 B dom
    obtain ⟨lc,rc⟩ := Bool.and_eq_true_iff.mp ok
    cases ax with
    | some a =>
      obtain L|R := cut_contains c.base frac a p box.1
      · exact il _ lc (cut_domain dm box.1 frac a true) ⟨L,box.2⟩
      · exact ir _ rc (cut_domain dm box.1 frac a false) ⟨R,box.2⟩
    | none =>
      by_cases low : (S:ℝ)*f≤(cutPoint c.f0 c.f1 frac:ℝ)
      · exact il _ lc dm ⟨box.1,box.2.1,low⟩
      · exact ir _ rc dm ⟨box.1,le_of_not_ge low,box.2.2⟩

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
