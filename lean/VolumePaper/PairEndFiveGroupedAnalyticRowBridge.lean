import VolumePaper.PairEndFiveGroupedAnalyticRawRows
import VolumePaper.PairEndFiveGroupedAnalyticRawBridge
import VolumePaper.PairEndFiveGroupedAnalyticDataCheck

namespace VolumePaper.PairEnd.FiveGroupedAnalytic.Selected

def liftRow (r : RawSelected.Row) : Row := ⟨Raw.box r.B,r.k,r.K⟩
def liftBatch (b : RawSelected.Batch) : Batch := ⟨b.third,b.angle,b.rows.map liftRow⟩

theorem liftBatch_checked (b : RawSelected.Batch) : batchOK (liftBatch b)=RawSelected.batchOK b := by
  change (b.rows.map liftRow).all (rowOK b.third b.angle)=_
  rw [List.all_map] <;> rfl

end VolumePaper.PairEnd.FiveGroupedAnalytic.Selected
