import VolumePaper.PairEndSevenCappedData
import VolumePaper.PairEndQuarterSevenSlabs

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model
noncomputable section

theorem compact_seven_capped {r : ℕ} (small : r+3≤7) (round : roundedTailCount (r+3)≤7)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (bb : 1/10≤(spectralPoint v).b ∧ (spectralPoint v).b≤42) :
    7/9+2/(9*(7:ℝ))<rho v 2 := by
  let forest : Fin 10→QuarterSevenTree := ![SevenCapped.treeSlab0,SevenCapped.treeSlab1,SevenCapped.treeSlab2,SevenCapped.treeSlab3,SevenCapped.treeSlab4,SevenCapped.treeSlab5,SevenCapped.treeSlab6,SevenCapped.treeSlab7,SevenCapped.treeSlab8,SevenCapped.treeSlab9]
  have valid (i : Fin 10) : quarterCheck (forest i) (sevenSlab i)=true := by
    fin_cases i
    · exact SevenCapped.validSlab0
    · exact SevenCapped.validSlab1
    · exact SevenCapped.validSlab2
    · exact SevenCapped.validSlab3
    · exact SevenCapped.validSlab4
    · exact SevenCapped.validSlab5
    · exact SevenCapped.validSlab6
    · exact SevenCapped.validSlab7
    · exact SevenCapped.validSlab8
    · exact SevenCapped.validSlab9
  exact physical_from_quarter_seven_ten (by omega) round forest valid v vp ord mass bb

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
