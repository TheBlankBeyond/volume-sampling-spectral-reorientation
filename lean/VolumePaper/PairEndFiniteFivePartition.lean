import VolumePaper.PairEndFiniteFiveCover
import VolumePaper.PairEndFiniteCompactTree

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact

structure FiveBox where
  base : Box
  f0 : ℤ
  f1 : ℤ
deriving Repr, DecidableEq

def fiveClip (d : ℕ) (X : FiveBox) : FiveBox :=
  let B := X.base
  let I := min (min B.a1 B.b1) (S-B.j0-X.f0)
  let J := min (min B.j1 I) (S-B.a0-X.f0)
  let K := min (min X.f1 J) (S-B.a0-B.j0)
  let a := max (max (max (max B.a0 B.j0) X.f0) (S/(d+3:ℕ))) (S-((d+2:ℕ):ℤ)*J)
  let j := max (max B.j0 X.f0) ((S-I)/(d+2:ℕ))
  let f := max X.f0 ((S-I-J)/(d+1:ℕ))
  ⟨{B with a0:=a, a1:=I, j0:=j, j1:=J}, f, K⟩

def fiveChild (X : FiveBox) (ax : Option Axis) (side : Bool) : FiveBox :=
  match ax with
  | some a => {X with base := child X.base a side}
  | none => if side then {X with f1:=(X.f0+X.f1)/2} else {X with f0:=(X.f0+X.f1)/2}

inductive FiveTree
  | empty
  | ordinary (k : Mark)
  | water (k : Mark)
  | branch (ax : Option Axis) (l r : FiveTree)
deriving Repr

def fiveCheck (d : ℕ) : FiveTree → FiveBox → Bool
  | t,B =>
    let c := fiveClip d B
    let b := c.base
    match t with
    | .empty => decide (b.a1<b.a0 ∨ b.j1<b.j0 ∨ c.f1<c.f0)
    | .ordinary k => k != .empty && decide (0<md b.b1 (b.b1+S)+md b.h0 (b.b1+(moments (d+3) b).lower)) && pass (d+3) b k
    | .water k => k != .empty && decide (0<md b.b1 (b.b1+S)+md b.h0 (b.b1+(fiveMoments d b c.f0).lower)) && fivePass d b c.f0 c.f1 k
    | .branch ax l r => fiveCheck d l (fiveChild c ax true) && fiveCheck d r (fiveChild c ax false)

noncomputable section
open Finset VolumePaper.Model

def fiveInside (X : FiveBox) (p : Point) (f : ℝ) := inside X.base p ∧ encl X.f0 X.f1 f

private theorem enclose_of_real {l u : ℤ} {x : ℝ} (lo : realUnit l≤x) (hi : x≤realUnit u) : encl l u x := by
  simpa only [encl,realUnit,div_le_iff₀ fixedScale_pos,le_div_iff₀ fixedScale_pos,mul_comm x] using And.intro lo hi

private theorem clip_sizes {r d : ℕ} (sz : r≤d) (w : Fin (r+3)→ℝ) (wp : ∀i,0≤w i)
    (wo : Antitone w) (mass : ∑i,w i=1) :
    w 0+w 1+w 2≤1 ∧ 1≤((d+3:ℕ):ℝ)*w 0 ∧ 1≤w 0+((d+2:ℕ):ℝ)*w 1 ∧ 1≤w 0+w 1+((d+1:ℕ):ℝ)*w 2 := by
  let R := fun i : Fin r => w i.succ.succ.succ
  have top (i : Fin r) : R i≤w 2 := wo (by change (2:ℕ) ≤ i.val+1+1+1;omega)
  have cap := sum_le_sum (s:=univ) (fun i _ => top i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at cap
  have all : (∑i,w i)=w 0+(w 1+(w 2+∑i,R i)) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ];rfl
  have rp : 0≤∑i,R i := sum_nonneg (fun i _ => wp _)
  have c := cap.trans (mul_le_mul_of_nonneg_right (show (r:ℝ)≤d by exact_mod_cast sz) (wp _))
  have aj : w 1≤w 0 := wo (Fin.zero_le _)
  have jf : w 2≤w 1 := wo (by change (1:ℕ)≤2;decide)
  push_cast
  have t : 1≤w 0+w 1+(d+1:ℝ)*w 2 := by linarith only [mass,all,c]
  have j : 1≤w 0+(d+2:ℝ)*w 1 := by nlinarith only [t,mul_le_mul_of_nonneg_left jf (show 0≤(d+1:ℝ) by positivity)]
  refine ⟨by linarith only [mass,all,rp],?_,j,t⟩
  nlinarith only [j,mul_le_mul_of_nonneg_left aj (show 0≤(d+2:ℝ) by positivity)]

theorem five_clip_domain (d : ℕ) (X : FiveBox) (dm : boxDomain X.base) : boxDomain (fiveClip d X).base := by
  dsimp [fiveClip,boxDomain] at *
  omega

theorem five_clip_physical {r d : ℕ} (sz : r≤d) (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i)
    (ord : Antitone v) (mass : ∑i,spectralTail v i=1) (X : FiveBox)
    (inx : fiveInside X (spectralPoint v) (spectralTail v 2)) :
    fiveInside (fiveClip d X) (spectralPoint v) (spectralTail v 2) := by
  let w := spectralTail v
  let B := X.base
  let p := spectralPoint v
  let I := min (min B.a1 B.b1) (S-B.j0-X.f0)
  let J := min (min B.j1 I) (S-B.a0-X.f0)
  let K := min (min X.f1 J) (S-B.a0-B.j0)
  obtain ⟨insideB,insideF⟩ := inx
  obtain ⟨al,au⟩ := enclosed_real insideB.2.2.1
  obtain ⟨jl,ju⟩ := enclosed_real insideB.2.2.2
  obtain ⟨fl,fu⟩ := enclosed_real insideF
  obtain ⟨_,bu⟩ := enclosed_real insideB.1
  have wo : Antitone w := fun _ _ h => ord (Nat.add_le_add_left h _)
  obtain ⟨total,amax,jmax,fmax⟩ := clip_sizes sz w (fun _ => (vp _).le) wo mass
  change w 0≤realUnit B.a1 at au
  change w 1≤realUnit B.j1 at ju
  change w 2≤realUnit X.f1 at fu
  change realUnit B.a0≤w 0 at al
  change realUnit B.j0≤w 1 at jl
  change realUnit X.f0≤w 2 at fl
  have ab : w 0≤p.b := ord (by change 1≤2+0;decide)
  have ja : w 1≤w 0 := wo (Fin.zero_le _)
  have fj : w 2≤w 1 := wo (by change (1:ℕ)≤2;decide)
  have ia : w 0≤realUnit I := by
    simp only [I,realUnit_min,realUnit_sub,realUnit_scale]
    exact le_min (le_min au (ab.trans bu)) (by linarith only [total,jl,fl])
  have jj : w 1≤realUnit J := by
    simp only [J,realUnit_min,realUnit_sub,realUnit_scale]
    exact le_min (le_min ju (ja.trans ia)) (by linarith only [total,al,fl])
  have kk : w 2≤realUnit K := by
    simp only [K,realUnit_min,realUnit_sub,realUnit_scale]
    exact le_min (le_min fu (fj.trans jj)) (by linarith only [total,al,jl])
  have aM := rounded_divisor_lower S (y:=d+3) (by omega)
  have jM := rounded_divisor_lower (S-I) (y:=d+2) (by omega)
  have fM := rounded_divisor_lower (S-I-J) (y:=d+1) (by omega)
  simp only [realUnit_sub,realUnit_scale] at aM jM fM
  have ac : realUnit (S/((d+3:ℕ):ℤ))≤w 0 := aM.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [amax]))
  have jc : realUnit ((S-I)/((d+2:ℕ):ℤ))≤w 1 := jM.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [jmax,ia]))
  have fc : realUnit ((S-I-J)/((d+1:ℕ):ℤ))≤w 2 := fM.trans ((div_le_iff₀ (by positivity)).mpr (by linarith only [fmax,ia,jj]))
  have ajc : realUnit (S-((d+2:ℕ):ℤ)*J)≤w 0 := by
    simp only [realUnit_sub,realUnit_scale,unit_int_multiple,Int.cast_natCast]
    nlinarith only [jmax,mul_le_mul_of_nonneg_left jj (Nat.cast_nonneg (α:=ℝ) (d+2))]
  refine ⟨⟨insideB.1,insideB.2.1,enclose_of_real ?_ ia,enclose_of_real ?_ jj⟩,enclose_of_real ?_ kk⟩
  · change realUnit (max (max (max (max B.a0 B.j0) X.f0) (S/((d+3:ℕ):ℤ))) (S-((d+2:ℕ):ℤ)*J))≤w 0
    simp only [realUnit_max]
    exact max_le (max_le (max_le (max_le al (jl.trans ja)) (fl.trans (fj.trans ja))) ac) ajc
  · change realUnit (max (max B.j0 X.f0) ((S-I)/((d+2:ℕ):ℤ)))≤w 1
    simp only [realUnit_max]
    exact max_le (max_le jl (fl.trans fj)) jc
  · change realUnit (max X.f0 ((S-I-J)/((d+1:ℕ):ℤ)))≤w 2
    rw [realUnit_max];exact max_le fl fc

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
