import VolumePaper.PairEndFiniteCompactTree
import VolumePaper.PairEndOnsetSlabs

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model
noncomputable section

def blockSlab (i : Fin 9) : Box := Onset.slabBox i.castSucc

theorem physical_from_nine {m d : ℕ} (d2 : 2≤d) (size : m≤d) (round : roundedTailCount (m+2)≤d+2)
    (forest : Fin 9 → Tree) (covers : ∀i,check (d+2) (forest i) (blockSlab i)=true)
    (v : Fin (2+(m+2))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (bb : 1/10≤(spectralPoint v).b ∧ (spectralPoint v).b≤21) :
    7/9+2/(9*((d+2:ℕ):ℝ))<rho v 2 := by
  let p := spectralPoint v
  obtain ⟨_,hp,h1,a0,a1,j0,j1,_⟩ := physical_spectral_point_domain v vp ord mass
  change 1/10≤p.b ∧ p.b≤21 at bb
  have slab (i : Fin 9) (lo : (Onset.leftCut i.castSucc:ℝ)≤(S:ℝ)*p.b) (hi : (S:ℝ)*p.b≤(Onset.rightCut i.castSucc:ℝ)) :
      7/9+2/(9*((d+2:ℕ):ℝ)) < rho v 2 := by
    apply checked_finite_tree d2 size round v vp ord mass (forest i) (blockSlab i) (covers i)
    · unfold boxDomain
      fin_cases i <;> decide
    · refine ⟨⟨lo,hi⟩,?_,?_,?_⟩
      all_goals
        simp only [encl,blockSlab,Onset.slabBox,Int.cast_zero]
        norm_num [S] at *
        constructor <;> linarith only [hp,h1,a0,a1,j0,j1]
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

