import VolumePaper.PairEndFiniteSevenTree
import VolumePaper.PairEndFiniteCompactSlabs
import VolumePaper.PairEndOnsetSlabs

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model
noncomputable section

def sevenRight (i : Fin 10) : ℤ := if i=9 then 42*S else Onset.rightCut i
def sevenSlab (i : Fin 10) : FiveBox := ⟨{ Onset.slabBox i with b1:=sevenRight i },0,S⟩

theorem physical_from_seven_ten {r : ℕ} (size : r≤4) (round : roundedTailCount (r+3)≤7)
    (forest : Fin 10 → SevenTree) (covers : ∀i,sevenCheck (forest i) (sevenSlab i)=true)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (bb : 1/10≤(spectralPoint v).b ∧ (spectralPoint v).b≤42) :
    7/9+2/(9*(7:ℝ))<rho v 2 := by
  let p := spectralPoint v
  obtain ⟨_,hp,h1,a0,a1,j0,j1,_⟩ := physical_spectral_point_domain v vp ord mass
  change 1/10≤p.b ∧ p.b≤42 at bb
  have slab (i : Fin 10) (lo : (Onset.leftCut i:ℝ)≤(S:ℝ)*p.b) (hi : (S:ℝ)*p.b≤(sevenRight i:ℝ)) :
      7/9+2/(9*(7:ℝ)) < rho v 2 := by
    apply checked_seven_tree size round v vp ord mass (forest i) (sevenSlab i) (covers i)
    · unfold boxDomain
      fin_cases i <;> decide
    · have f0 : 0≤spectralTail v 2 := (vp _).le
      have f1 : spectralTail v 2≤1 := (ord (show (1:Fin (r+3)).natAdd 2≤(2:Fin (r+3)).natAdd 2 by change 2+1≤2+2;decide)).trans j1
      refine ⟨⟨⟨lo,hi⟩,?_,?_,?_⟩,?_⟩
      all_goals
        simp only [encl,sevenSlab,sevenRight,Onset.slabBox,Int.cast_zero]
        norm_num [S] at *
        constructor <;> linarith only [hp,h1,a0,a1,j0,j1,f0,f1]
  by_cases h0 : p.b≤1/4
  · apply slab (0: Fin 10)
    · change 100000000≤1000000000*p.b
      linarith [bb.1,bb.2]
    · change 1000000000*p.b≤250000000
      linarith [bb.1,bb.2]
  by_cases h1 : p.b≤1/2
  · apply slab (1: Fin 10)
    · change 250000000≤1000000000*p.b
      linarith [bb.1,bb.2]
    · change 1000000000*p.b≤500000000
      linarith [bb.1,bb.2]
  by_cases h2 : p.b≤1
  · apply slab (2: Fin 10)
    · change 500000000≤1000000000*p.b
      linarith [bb.1,bb.2]
    · change 1000000000*p.b≤1000000000
      linarith [bb.1,bb.2]
  by_cases h3 : p.b≤2
  · apply slab (3: Fin 10)
    · change 1000000000≤1000000000*p.b
      linarith [bb.1,bb.2]
    · change 1000000000*p.b≤2000000000
      linarith [bb.1,bb.2]
  by_cases h4 : p.b≤4
  · apply slab (4: Fin 10)
    · change 2000000000≤1000000000*p.b
      linarith [bb.1,bb.2]
    · change 1000000000*p.b≤4000000000
      linarith [bb.1,bb.2]
  by_cases h5 : p.b≤8
  · apply slab (5: Fin 10)
    · change 4000000000≤1000000000*p.b
      linarith [bb.1,bb.2]
    · change 1000000000*p.b≤8000000000
      linarith [bb.1,bb.2]
  by_cases h6 : p.b≤12
  · apply slab (6: Fin 10)
    · change 8000000000≤1000000000*p.b
      linarith [bb.1,bb.2]
    · change 1000000000*p.b≤12000000000
      linarith [bb.1,bb.2]
  by_cases h7 : p.b≤16
  · apply slab (7: Fin 10)
    · change 12000000000≤1000000000*p.b
      linarith [bb.1,bb.2]
    · change 1000000000*p.b≤16000000000
      linarith [bb.1,bb.2]
  by_cases h8 : p.b≤21
  · apply slab (8:Fin 10)
    · change 16000000000≤1000000000*p.b
      linarith [bb.1,bb.2]
    · change 1000000000*p.b≤21000000000
      linarith [bb.1,bb.2]
  apply slab (9:Fin 10)
  · change 21000000000≤1000000000*p.b
    linarith [bb.1,bb.2]
  · change 1000000000*p.b≤42000000000
    linarith [bb.1,bb.2]

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
