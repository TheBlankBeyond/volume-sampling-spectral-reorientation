import VolumePaper.PairEndFiveDeckCertificate
import VolumePaper.PairEndDirectUpperAbsolute

namespace VolumePaper.PairEnd.FiveSpectral
open Finset VolumePaper.Model
open scoped BigOperators

def S : ℤ := 1000000000

structure Interval where
  lo : ℤ
  hi : ℤ
  deriving Repr

structure Box where
  b : Interval
  h : Interval
  a : Interval
  j : Interval
  f : Interval
  deriving Repr

def holds (e : Interval) (x : ℝ) : Prop := (e.lo:ℝ)≤(S:ℝ)*x ∧ (S:ℝ)*x≤(e.hi:ℝ)

def fits (B : Box) (v : Fin 5→ℝ) : Prop :=
  holds B.b (v 1) ∧ holds B.h (v 1/v 0) ∧
  holds B.a (v 2) ∧ holds B.j (v 3) ∧ holds B.f (v 4)

def clip (B : Box) : Box :=
  let I := min (min B.a.hi B.b.hi) (S-B.j.lo-B.f.lo)
  let J := min (min B.j.hi I) (S-B.a.lo-B.f.lo)
  let K := min (min B.f.hi J) (S-B.a.lo-B.j.lo)
  let A := max (max B.a.lo B.j.lo) (max B.f.lo (S-2*J))
  let b := max (max B.j.lo B.f.lo) ((S-I)/2)
  let f := max B.f.lo (S-I-J)
  ⟨B.b,B.h,⟨A,I⟩,⟨b,J⟩,⟨f,K⟩⟩

theorem clip_preserves_actual (B : Box) (v : Fin 5→ℝ) (order : Antitone v)
    (mass : v 2+v 3+v 4=1) (fit : fits B v) :
    fits (clip B) v := by
  obtain ⟨hb,hh,ha,hj,hf⟩ := fit
  have sp : 0<(S:ℝ) := by norm_num [S]
  have Ab := mul_le_mul_of_nonneg_left (order (show (1:Fin 5)≤2 by decide)) sp.le
  have jA := mul_le_mul_of_nonneg_left (order (show (2:Fin 5)≤3 by decide)) sp.le
  have fj := mul_le_mul_of_nonneg_left (order (show (3:Fin 5)≤4 by decide)) sp.le
  have m := congrArg (fun x : ℝ => (S:ℝ)*x) mass
  have I : (S:ℝ)*v 2≤((clip B).a.hi:ℝ) := by
    simp only [clip,Int.cast_min,Int.cast_sub,le_min_iff]
    exact ⟨⟨ha.2,Ab.trans hb.2⟩,by linarith only [m,hj.1,hf.1]⟩
  have J : (S:ℝ)*v 3≤((clip B).j.hi:ℝ) := by
    change (S:ℝ)*v 3≤(min (min B.j.hi (clip B).a.hi) (S-B.a.lo-B.f.lo):ℤ)
    simp only [Int.cast_min,Int.cast_sub,le_min_iff]
    exact ⟨⟨hj.2,jA.trans I⟩,by linarith only [m,ha.1,hf.1]⟩
  have K : (S:ℝ)*v 4≤((clip B).f.hi:ℝ) := by
    change (S:ℝ)*v 4≤(min (min B.f.hi (clip B).j.hi) (S-B.a.lo-B.j.lo):ℤ)
    simp only [Int.cast_min,Int.cast_sub,le_min_iff]
    exact ⟨⟨hf.2,fj.trans J⟩,by linarith only [m,ha.1,hj.1]⟩
  have A : ((clip B).a.lo:ℝ)≤(S:ℝ)*v 2 := by
    change ((max (max B.a.lo B.j.lo) (max B.f.lo (S-2*(clip B).j.hi)):ℤ):ℝ)≤_
    simp only [Int.cast_max,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,max_le_iff]
    exact ⟨⟨ha.1,hj.1.trans jA⟩,⟨hf.1.trans (fj.trans jA),by linarith only [m,J,fj]⟩⟩
  have B' : ((clip B).j.lo:ℝ)≤(S:ℝ)*v 3 := by
    change ((max (max B.j.lo B.f.lo) ((S-(clip B).a.hi)/2):ℤ):ℝ)≤_
    simp only [Int.cast_max,max_le_iff]
    have ep := Int.ediv_mul_le (S-(clip B).a.hi) (by decide : (2:ℤ)≠0)
    have E : (((S-(clip B).a.hi)/2:ℤ):ℝ)*2≤(S:ℝ)-((clip B).a.hi:ℝ) := by exact_mod_cast ep
    exact ⟨⟨hj.1,hf.1.trans fj⟩,by linarith only [m,E,I,fj]⟩
  have F : ((clip B).f.lo:ℝ)≤(S:ℝ)*v 4 := by
    change ((max B.f.lo (S-(clip B).a.hi-(clip B).j.hi):ℤ):ℝ)≤_
    simp only [Int.cast_max,Int.cast_sub,max_le_iff]
    exact ⟨hf.1,by linarith only [m,I,J]⟩
  exact ⟨hb,hh,⟨A,I⟩,⟨B',J⟩,⟨F,K⟩⟩

def q (i : ℤ) : ℚ := (i:ℚ)/(S:ℚ)

def deckBox (B : Box) : FiveDeck.Box :=
  ⟨q B.b.lo,q B.b.hi,q B.h.lo,q B.h.hi,q B.a.lo,q B.j.lo,q B.f.lo⟩

theorem deck_fits (B : Box) (v : Fin 5→ℝ) (h : fits B v) :
    FiveDeck.fits (deckBox B) v := by
  have sc : 0<(S:ℝ) := by norm_num [S]
  simp only [FiveDeck.fits,deckBox,q,Rat.cast_div,Rat.cast_intCast,div_le_iff₀ sc,
    le_div_iff₀ sc,mul_comm _ (S:ℝ)]
  exact ⟨h.1.1,h.1.2,h.2.1.1,h.2.1.2,h.2.2.1.1,h.2.2.2.1.1,h.2.2.2.2.1⟩

#print axioms clip_preserves_actual
#print axioms deck_fits
end VolumePaper.PairEnd.FiveSpectral
