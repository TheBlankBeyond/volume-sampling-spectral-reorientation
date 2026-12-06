import VolumePaper.PairEndOnsetData
import VolumePaper.PairEndOnsetSlabs

namespace VolumePaper.PairEnd.DirectCover.Onset
open Finset VolumePaper.Model
noncomputable section

theorem compact_finite_tail_onset_padded {m N : ℕ} (hm : 22≤N) (size : m+2≤N) (v : Fin (2+(m+2))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (bb : 1/10≤(spectralPoint v).b ∧ (spectralPoint v).b≤54) :
    7/9+2/(9*(N:ℝ)) < rho v 2 := by
  let forest : Fin 10 → Tree := ![Data.treeSlab0,Data.treeSlab1,Data.treeSlab2,Data.treeSlab3,Data.treeSlab4,Data.treeSlab5,Data.treeSlab6,Data.treeSlab7,Data.treeSlab8,Data.treeSlab9]
  have valid (i : Fin 10) : check (forest i) (slabBox i)=true := by
    fin_cases i
    · exact Data.validSlab0
    · exact Data.validSlab1
    · exact Data.validSlab2
    · exact Data.validSlab3
    · exact Data.validSlab4
    · exact Data.validSlab5
    · exact Data.validSlab6
    · exact Data.validSlab7
    · exact Data.validSlab8
    · exact Data.validSlab9
  exact physical_from_ten_slabs_padded forest valid hm size v vp ord mass bb


theorem compact_finite_tail_onset {m : ℕ} (hm : 22≤m+2) (v : Fin (2+(m+2))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (bb : 1/10≤(spectralPoint v).b ∧ (spectralPoint v).b≤54) :
    7/9+2/(9*((m+2:ℕ):ℝ)) < rho v 2 :=
  compact_finite_tail_onset_padded hm le_rfl v vp ord mass bb
end
end VolumePaper.PairEnd.DirectCover.Onset
