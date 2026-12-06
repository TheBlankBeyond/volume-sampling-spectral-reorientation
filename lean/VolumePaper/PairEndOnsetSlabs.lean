import VolumePaper.PairEndOnsetReal

namespace VolumePaper.PairEnd.DirectCover.Onset
open VolumePaper.Model Finset
noncomputable section

def leftCut : Fin 10 → ℤ :=
  ![100000000,250000000,500000000,1000000000,2000000000,4000000000,8000000000,12000000000,16000000000,21000000000]

def rightCut : Fin 10 → ℤ :=
  ![250000000,500000000,1000000000,2000000000,4000000000,8000000000,12000000000,16000000000,21000000000,54000000000]

def slabBox (i : Fin 10) : Box := ⟨leftCut i,rightCut i,0,S,0,S,0,S⟩

theorem physical_from_ten_slabs_padded (forest : Fin 10 → Tree) (covers : ∀i,check (forest i) (slabBox i)=true)
    {m N : ℕ} (hm : 22≤N) (size : m+2≤N) (v : Fin (2+(m+2))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : ∑i,spectralTail v i=1) (bb : 1/10≤(spectralPoint v).b ∧ (spectralPoint v).b≤54) :
    7/9+2/(9*(N:ℝ)) < rho v 2 := by
  let p := spectralPoint v
  obtain ⟨_,hp,h1,a0,a1,j0,j1,_⟩ := physical_spectral_point_domain v vp ord mass
  change 1/10≤p.b ∧ p.b≤54 at bb
  have slab (i : Fin 10) (lo : (leftCut i:ℝ)≤(S:ℝ)*p.b) (hi : (S:ℝ)*p.b≤(rightCut i:ℝ)) :
      7/9+2/(9*(N:ℝ)) < rho v 2 := by
    apply checked_tree_at_spectrum_padded hm size v vp ord mass (forest i) (slabBox i) (covers i)
    · unfold boxDomain
      fin_cases i <;> decide
    · refine ⟨⟨lo,hi⟩,?_,?_,?_⟩
      all_goals
        simp only [encl,slabBox,Int.cast_zero]
        norm_num [S] at *
        constructor <;> linarith only [hp,h1,a0,a1,j0,j1]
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
  · apply slab (8: Fin 10)
    · change 16000000000≤1000000000*p.b
      linarith [bb.1,bb.2]
    · change 1000000000*p.b≤21000000000
      linarith [bb.1,bb.2]
  apply slab (9: Fin 10)
  · change 21000000000≤1000000000*p.b
    linarith [bb.1,bb.2]
  · change 1000000000*p.b≤54000000000
    linarith [bb.1,bb.2]


theorem physical_from_ten_slabs (forest : Fin 10 → Tree) (covers : ∀i,check (forest i) (slabBox i)=true)
    {m : ℕ} (hm : 22≤m+2) (v : Fin (2+(m+2))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : ∑i,spectralTail v i=1) (bb : 1/10≤(spectralPoint v).b ∧ (spectralPoint v).b≤54) :
    7/9+2/(9*((m+2:ℕ):ℝ)) < rho v 2 :=
  physical_from_ten_slabs_padded forest covers hm le_rfl v vp ord mass bb
end
end VolumePaper.PairEnd.DirectCover.Onset
