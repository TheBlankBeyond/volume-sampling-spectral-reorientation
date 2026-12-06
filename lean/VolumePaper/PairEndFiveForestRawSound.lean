import VolumePaper.PairEndFiveForestRaw
import VolumePaper.PairEndFiveForestRawSlotBridge
import VolumePaper.PairEndFiveForestCached

namespace VolumePaper.PairEnd.FiveSpectral.ForestRaw
open VolumePaper.Model FiveGroupedAnalytic

def liftMark : Mark→FiveSpectral.Mark
  | .prefix K=>.prefix K
  | .four K=>.four K
  | .soules K=>.soules K
  | .deleteA K t=>.deleteA K t
  | .deleteR=>.deleteR
  | .tiltA K t i=>.tiltA K t i
  | .tiltR i=>.tiltR i

theorem basic_eq (B : Raw.Box) (third : Bool) (m : Mark) :
    basic B third m=validMark (Raw.box B) third (liftMark m) := by cases m <;> rfl

theorem fixed_eq (B : Raw.Box) (third : Bool) (s : Slot) (K : ℤ) :
    fixed B third s K=CoreFast.test (Raw.box B) third (entry s) K := by
  unfold fixed CoreFast.test
  rw [←slot_agrees]
  rfl

def realCoord : Coord→Coordinate
  | .b=>.b
  | .h=>.h
  | .a=>.a
  | .j=>.j
  | .f=>.f

theorem left_eq (B : Raw.Box) (i : Coord) :
    Raw.box (left (clip B) i)=FiveSpectral.left (FiveSpectral.clip (Raw.box B)) (realCoord i) := by cases i <;> rfl

theorem right_eq (B : Raw.Box) (i : Coord) :
    Raw.box (right (clip B) i)=FiveSpectral.right (FiveSpectral.clip (Raw.box B)) (realCoord i) := by cases i <;> rfl

theorem paid_row (L : Group) (r : Raw.Box) (mem : r∈L.rows) :
    OriginalLower fiveDirectConstant (Raw.box r) := by
  cases L with
  | templateList t ok => exact (CachedForest.templateList t ok).good r mem
  | groupedList g ok => exact (CachedForest.groupedList g ok).good r mem

theorem known_sound (L : Group) (i : ℕ) (B : Raw.Box) (ok : lookup L i B=true) :
    OriginalLower fiveDirectConstant (Raw.box B) := by
  unfold lookup at ok;split at ok
  · rename_i r found;rw [←of_decide_eq_true ok];exact paid_row L r (List.mem_of_getElem? found)
  · contradiction

theorem sound (p : Plan) (B : Raw.Box) (ok : check B p=true) : OriginalLower fiveDirectConstant (Raw.box B) := by
  induction p generalizing B with
  | empty =>
    intro v vp ord mass fit;exact (no_fit (B:=FiveSpectral.clip (Raw.box B)) ok (clip_preserves_actual _ v ord mass fit)).elim
  | known L i =>
    intro v vp ord mass fit;exact known_sound L i (clip B) ok v vp ord mass (clip_preserves_actual _ v ord mass fit)
  | analytic actual third m =>
    obtain ⟨eq,ch⟩ := Bool.and_eq_true_iff.mp ok
    have lower := mark_sound _ third (liftMark m) (basic_eq _ _ _ ▸ ch)
    intro v vp ord mass fit
    exact lower v vp ord mass ((congrArg Raw.box (of_decide_eq_true eq)) ▸ clip_preserves_actual _ v ord mass fit)
  | fixed actual third s K =>
    obtain ⟨eq,ch⟩ := Bool.and_eq_true_iff.mp ok
    have lower := CoreFast.test_sound _ third (entry s) K (fixed_eq _ _ _ _ ▸ ch)
    intro v vp ord mass fit
    exact lower v vp ord mass ((congrArg Raw.box (of_decide_eq_true eq)) ▸ clip_preserves_actual _ v ord mass fit)
  | binary i l r hl hr =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact binary_assembly _ _ (realCoord i) (left_eq B i ▸ hl _ a) (right_eq B i ▸ hr _ b)
  | reset actual rest hr =>
    obtain ⟨eq,good⟩ := Bool.and_eq_true_iff.mp ok
    exact of_decide_eq_true eq ▸ hr _ good

end VolumePaper.PairEnd.FiveSpectral.ForestRaw
