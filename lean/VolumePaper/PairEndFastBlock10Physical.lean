import VolumePaper.PairEndFastBlock10Data
import VolumePaper.PairEndAnyFixedSlabs

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model
noncomputable section

theorem compact_fast_block10 {r : ℕ} (small : r+3≤10) (round : roundedTailCount (r+3)≤10)
    (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (bb : 1/10≤(spectralPoint v).b ∧ (spectralPoint v).b≤21) :
    7/9+2/(9*(10:ℝ))<rho v 2 := by
  let forest : Fin 9→AnyFixedTree := ![FastBlock10.treeSlab0,FastBlock10.treeSlab1,FastBlock10.treeSlab2,FastBlock10.treeSlab3,FastBlock10.treeSlab4,FastBlock10.treeSlab5,FastBlock10.treeSlab6,FastBlock10.treeSlab7,FastBlock10.treeSlab8]
  have valid (i : Fin 9) : anyFixedCheck 7 (forest i) (fiveSlab i)=true := by
    fin_cases i
    · exact FastBlock10.validSlab0
    · exact FastBlock10.validSlab1
    · exact FastBlock10.validSlab2
    · exact FastBlock10.validSlab3
    · exact FastBlock10.validSlab4
    · exact FastBlock10.validSlab5
    · exact FastBlock10.validSlab6
    · exact FastBlock10.validSlab7
    · exact FastBlock10.validSlab8
  exact physical_from_any_fixed_nine (d:=7) (by decide) (by omega) round forest valid v vp ord mass bb

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact





