import VolumePaper.PairEndFastBlock16Data
import VolumePaper.PairEndFiniteFiveSlabs

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model
noncomputable section

theorem compact_fast_block16 {r : ℕ} (small : r+3≤16) (round : roundedTailCount (r+3)≤16)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (bb : 1/10≤(spectralPoint v).b ∧ (spectralPoint v).b≤21) :
    7/9+2/(9*(16:ℝ))<rho v 2 := by
  let forest : Fin 9→FiveTree := ![FastBlock16.treeSlab0,FastBlock16.treeSlab1,FastBlock16.treeSlab2,FastBlock16.treeSlab3,FastBlock16.treeSlab4,FastBlock16.treeSlab5,FastBlock16.treeSlab6,FastBlock16.treeSlab7,FastBlock16.treeSlab8]
  have valid (i : Fin 9) : fiveCheck 13 (forest i) (fiveSlab i)=true := by
    fin_cases i
    · exact FastBlock16.validSlab0
    · exact FastBlock16.validSlab1
    · exact FastBlock16.validSlab2
    · exact FastBlock16.validSlab3
    · exact FastBlock16.validSlab4
    · exact FastBlock16.validSlab5
    · exact FastBlock16.validSlab6
    · exact FastBlock16.validSlab7
    · exact FastBlock16.validSlab8
  exact physical_from_five_nine (d:=13) (by decide) (by omega) round forest valid v vp ord mass bb

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact





