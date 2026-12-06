import VolumePaper.PairEndFiveForestGeneric
import VolumePaper.PairEndFiveRatioLeaves
import VolumePaper.PairEndFiveTemplateFast

namespace VolumePaper.PairEnd.FiveSpectral
open VolumePaper.Model

def templateCheck (trained : Bool) (B : Box) (i : ℕ) : Bool :=
  FiveTemplateFast.check B trained i 7561552812809 9000000000000

theorem templateCheck_sound (trained : Bool) (B : Box) (i : ℕ)
    (check : templateCheck trained B i=true) : OriginalLower fiveDirectConstant B := by
  intro v vp ord mass fit
  exact FiveDeck.accept_sound (deckBox B) fiveRatioIsolant (FiveTemplateFast.source trained i)
    (FiveTemplateFast.check_sound B trained i _ _ check)
    five_ratio_isolant_pos.le fiveDirectConstant five_ratio_isolant_strict
    v vp ord mass (deck_fits B v fit)

theorem apply_five_forest (trained : Bool) (T : Tree Mark) (B : Box)
    (ok : checkFast validMark (templateCheck trained) B T=true) : OriginalLower fiveDirectConstant B :=
  checkFast_sound validMark (templateCheck trained) fiveDirectConstant mark_sound
    (templateCheck_sound trained) T B ok

#print axioms apply_five_forest
end VolumePaper.PairEnd.FiveSpectral
