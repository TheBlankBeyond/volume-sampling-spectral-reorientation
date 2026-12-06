import VolumePaper.PairEndFiveForestRaw
import VolumePaper.PairEndFiveGroupedAnalyticRowBridge
import VolumePaper.PairEndFiveGroupedAnalyticIntegerBridge

namespace VolumePaper.PairEnd.FiveGroupedAnalytic.Selected

def lowerRow (r : Row) : RawSelected.Row := ⟨IntegerTarget.rawBox r.B, r.k, r.K⟩

def lowerBatch (b : Batch) : RawSelected.Batch := ⟨b.third, b.angle, b.rows.map lowerRow⟩

@[simp] theorem lift_lower_row (r : Row) : liftRow (lowerRow r)=r := rfl

theorem lift_lower_batch (b : Batch) : liftBatch (lowerBatch b)=b := by
  cases b with
  | mk third angle rows =>
    simp [liftBatch, lowerBatch, List.map_map, Function.comp_def]

def forestGroup (b : Batch) (ok : batchOK b=true) : FiveSpectral.ForestRaw.Group :=
  .groupedList (lowerBatch b) (by rw [←liftBatch_checked, lift_lower_batch]; exact ok)

end VolumePaper.PairEnd.FiveGroupedAnalytic.Selected

