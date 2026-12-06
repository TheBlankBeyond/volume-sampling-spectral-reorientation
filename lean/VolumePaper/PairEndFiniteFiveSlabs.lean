import VolumePaper.PairEndFiniteFiveTree
import VolumePaper.PairEndFiniteCompactSlabs
import VolumePaper.PairEndOnsetSlabs

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model
noncomputable section

def fiveSlab (i : Fin 9) : FiveBox := ⟨blockSlab i,0,S⟩

theorem physical_from_five_nine {r d : ℕ} (d1 : 1≤d) (size : r≤d) (round : roundedTailCount (r+3)≤d+3)
    (forest : Fin 9 → FiveTree) (covers : ∀i,fiveCheck d (forest i) (fiveSlab i)=true)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (bb : 1/10≤(spectralPoint v).b ∧ (spectralPoint v).b≤21) :
    7/9+2/(9*((d+3:ℕ):ℝ))<rho v 2 := by
  let p := spectralPoint v
  obtain ⟨_,hp,h1,a0,a1,j0,j1,_⟩ := physical_spectral_point_domain v vp ord mass
  change 1/10≤p.b ∧ p.b≤21 at bb
  have slab (i : Fin 9) (lo : (Onset.leftCut i.castSucc:ℝ)≤(S:ℝ)*p.b) (hi : (S:ℝ)*p.b≤(Onset.rightCut i.castSucc:ℝ)) :
      7/9+2/(9*((d+3:ℕ):ℝ)) < rho v 2 := by
    apply checked_five_tree d1 size round v vp ord mass (forest i) (fiveSlab i) (covers i)
    · unfold boxDomain
      fin_cases i <;> decide
    · have f0 : 0≤spectralTail v 2 := (vp _).le
      have f1 : spectralTail v 2≤1 := (ord (show (1:Fin (r+3)).natAdd 2≤(2:Fin (r+3)).natAdd 2 by change 2+1≤2+2;decide)).trans j1
      refine ⟨⟨⟨lo,hi⟩,?_,?_,?_⟩,?_⟩
      all_goals
        simp only [encl,fiveSlab,blockSlab,Onset.slabBox,Int.cast_zero]
        norm_num [S] at *
        constructor <;> linarith only [hp,h1,a0,a1,j0,j1,f0,f1]
  by_cases h0 : p.b≤1/4
  · apply slab (0: Fin 9)
    · change 100000000≤1000000000*p.b
      linarith [bb.1,bb.2]
    · change 1000000000*p.b≤250000000
      linarith [bb.1,bb.2]
  by_cases h1 : p.b≤1/2
  · apply slab (1: Fin 9)
    · change 250000000≤1000000000*p.b
      linarith [bb.1,bb.2]
    · change 1000000000*p.b≤500000000
      linarith [bb.1,bb.2]
  by_cases h2 : p.b≤1
  · apply slab (2: Fin 9)
    · change 500000000≤1000000000*p.b
      linarith [bb.1,bb.2]
    · change 1000000000*p.b≤1000000000
      linarith [bb.1,bb.2]
  by_cases h3 : p.b≤2
  · apply slab (3: Fin 9)
    · change 1000000000≤1000000000*p.b
      linarith [bb.1,bb.2]
    · change 1000000000*p.b≤2000000000
      linarith [bb.1,bb.2]
  by_cases h4 : p.b≤4
  · apply slab (4: Fin 9)
    · change 2000000000≤1000000000*p.b
      linarith [bb.1,bb.2]
    · change 1000000000*p.b≤4000000000
      linarith [bb.1,bb.2]
  by_cases h5 : p.b≤8
  · apply slab (5: Fin 9)
    · change 4000000000≤1000000000*p.b
      linarith [bb.1,bb.2]
    · change 1000000000*p.b≤8000000000
      linarith [bb.1,bb.2]
  by_cases h6 : p.b≤12
  · apply slab (6: Fin 9)
    · change 8000000000≤1000000000*p.b
      linarith [bb.1,bb.2]
    · change 1000000000*p.b≤12000000000
      linarith [bb.1,bb.2]
  by_cases h7 : p.b≤16
  · apply slab (7: Fin 9)
    · change 12000000000≤1000000000*p.b
      linarith [bb.1,bb.2]
    · change 1000000000*p.b≤16000000000
      linarith [bb.1,bb.2]
  apply slab (8: Fin 9)
  · change 16000000000≤1000000000*p.b
    linarith [bb.1,bb.2]
  · change 1000000000*p.b≤21000000000
    linarith [bb.1,bb.2]

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact



