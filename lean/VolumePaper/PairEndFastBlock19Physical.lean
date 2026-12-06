import VolumePaper.PairEndFastBlock19Data
import VolumePaper.PairEndFiniteFiveSlabs

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model
noncomputable section

theorem compact_fast_block19 {r : ℕ} (small : r+3≤19) (round : roundedTailCount (r+3)≤19)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (bb : 1/10≤(spectralPoint v).b ∧ (spectralPoint v).b≤21) :
    7/9+2/(9*(19:ℝ))<rho v 2 := by
  let forest : Fin 9→FiveTree := ![FastBlock19.treeSlab0,FastBlock19.treeSlab1,FastBlock19.treeSlab2,FastBlock19.treeSlab3,FastBlock19.treeSlab4,FastBlock19.treeSlab5,FastBlock19.treeSlab6,FastBlock19.treeSlab7,FastBlock19.treeSlab8]
  have valid (i : Fin 9) : fiveCheck 16 (forest i) (fiveSlab i)=true := by
    fin_cases i
    · exact FastBlock19.validSlab0
    · exact FastBlock19.validSlab1
    · exact FastBlock19.validSlab2
    · exact FastBlock19.validSlab3
    · exact FastBlock19.validSlab4
    · exact FastBlock19.validSlab5
    · exact FastBlock19.validSlab6
    · exact FastBlock19.validSlab7
    · exact FastBlock19.validSlab8
  exact physical_from_five_nine (d:=16) (by decide) (by omega) round forest valid v vp ord mass bb

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact





