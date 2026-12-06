import VolumePaper.PairEndFastBlock13Data
import VolumePaper.PairEndFiniteFiveSlabs

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model
noncomputable section

theorem compact_fast_block13 {r : ℕ} (small : r+3≤13) (round : roundedTailCount (r+3)≤13)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (bb : 1/10≤(spectralPoint v).b ∧ (spectralPoint v).b≤21) :
    7/9+2/(9*(13:ℝ))<rho v 2 := by
  let forest : Fin 9→FiveTree := ![FastBlock13.treeSlab0,FastBlock13.treeSlab1,FastBlock13.treeSlab2,FastBlock13.treeSlab3,FastBlock13.treeSlab4,FastBlock13.treeSlab5,FastBlock13.treeSlab6,FastBlock13.treeSlab7,FastBlock13.treeSlab8]
  have valid (i : Fin 9) : fiveCheck 10 (forest i) (fiveSlab i)=true := by
    fin_cases i
    · exact FastBlock13.validSlab0
    · exact FastBlock13.validSlab1
    · exact FastBlock13.validSlab2
    · exact FastBlock13.validSlab3
    · exact FastBlock13.validSlab4
    · exact FastBlock13.validSlab5
    · exact FastBlock13.validSlab6
    · exact FastBlock13.validSlab7
    · exact FastBlock13.validSlab8
  exact physical_from_five_nine (d:=10) (by decide) (by omega) round forest valid v vp ord mass bb

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact





