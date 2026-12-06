import VolumePaper.PairEndFiveCoreCoefficients
import VolumePaper.PairEndFiveGroupedAnalyticRawRows
import VolumePaper.PairEndFiveGroupedAnalyticRawBridge
import VolumePaper.PairEndFiveTemplateFastBatch

namespace VolumePaper.PairEnd.FiveSpectral.CachedForest
open VolumePaper.Model FiveGroupedAnalytic

deriving instance DecidableEq for Interval
deriving instance DecidableEq for Box

structure Group where
  rows : List Raw.Box
  good : ∀ r∈rows,OriginalLower fiveDirectConstant (Raw.box r)

def templateList (b : FiveTemplateFast.Batch) (hb : FiveTemplateFast.batchOK b=true) : Group :=
  ⟨b.rows,fun r mem v vp ord mass fit=>by
    have ok := (List.all_eq_true.mp hb) r mem
    exact FiveDeck.accept_sound _ fiveRatioIsolant (FiveTemplateFast.source b.trained b.idx)
      (FiveTemplateFast.raw_sound r b.trained b.idx _ _ ok) five_ratio_isolant_pos.le _
      five_ratio_isolant_strict v vp ord mass (deck_fits _ _ fit)⟩

def groupedList (b : RawSelected.Batch) (hb : RawSelected.batchOK b=true) : Group :=
  ⟨b.rows.map (·.B),fun B mem v vp ord mass fit=>by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    have ok := (List.all_eq_true.mp hb) r hr
    have eq := Raw.agreement r.B b.third b.angle RawSelected.coefficient r.k r.K
    apply accept_sound (Raw.box r.B) b.third b.angle RawSelected.coefficient r.k r.K _
      (by norm_num [RawSelected.coefficient]) five_ratio_isolant_strict _ v vp ord mass fit
    exact eq ▸ ok⟩

def lookup (L : Group) (i : ℕ) (B : Box) : Bool :=
  match L.rows[i]? with
  | some r => decide (Raw.box r=B)
  | none => false

theorem lookup_sound (L : Group) (i : ℕ) (B : Box) (check : lookup L i B=true) :
    OriginalLower fiveDirectConstant B := by
  unfold lookup at check;split at check
  · rename_i r found
    rw [←of_decide_eq_true check]
    exact L.good r (List.mem_of_getElem? found)
  · contradiction

inductive Plan
| empty
| known (L : Group) (i : ℕ)
| analytic (actual : Box) (third : Bool) (m : Mark)
| fixed (actual : Box) (third : Bool) (e : CoreFast.Entry) (K : ℤ)
| binary (axis : Coordinate) (l r : Plan)
| reset (actual : Box) (rest : Plan)

def check (B : Box) : Plan→Bool
  | .empty => infeasible (clip B)
  | .known L i => lookup L i (clip B)
  | .analytic actual third m => decide (clip B=actual) && validMark actual third m
  | .fixed actual third e K => decide (clip B=actual) && CoreFast.test actual third e K
  | .binary axis l r => check (left (clip B) axis) l && check (right (clip B) axis) r
  | .reset actual rest => decide (B=actual) && check actual rest

theorem sound (p : Plan) (B : Box) (ok : check B p=true) : OriginalLower fiveDirectConstant B := by
  induction p generalizing B with
  | empty =>
    intro v vp ord mass fit;exact (no_fit ok (clip_preserves_actual B v ord mass fit)).elim
  | known L i =>
    intro v vp ord mass fit;exact lookup_sound L i (clip B) ok v vp ord mass (clip_preserves_actual B v ord mass fit)
  | analytic actual third m =>
    obtain ⟨eq,ch⟩ := Bool.and_eq_true_iff.mp ok
    intro v vp ord mass fit
    exact mark_sound actual third m ch v vp ord mass (of_decide_eq_true eq ▸ clip_preserves_actual B v ord mass fit)
  | fixed actual third e K =>
    obtain ⟨eq,ch⟩ := Bool.and_eq_true_iff.mp ok
    intro v vp ord mass fit
    exact CoreFast.test_sound actual third e K ch v vp ord mass (of_decide_eq_true eq ▸ clip_preserves_actual B v ord mass fit)
  | binary i l r hl hr =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact binary_assembly _ _ i (hl _ a) (hr _ b)
  | reset actual rest hr =>
    obtain ⟨eq,ch⟩ := Bool.and_eq_true_iff.mp ok
    exact of_decide_eq_true eq ▸ hr actual ch

end VolumePaper.PairEnd.FiveSpectral.CachedForest
