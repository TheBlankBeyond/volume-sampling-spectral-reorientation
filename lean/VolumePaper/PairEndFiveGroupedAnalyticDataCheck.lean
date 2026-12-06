import VolumePaper.PairEndFiveGroupedAnalyticCheck
import VolumePaper.PairEndFiveAnalyticTargets

namespace VolumePaper.PairEnd.FiveGroupedAnalytic.Selected

structure Row where
  B : FiveSpectral.Box
  k : ℤ
  K : ℤ

def row (b C h H a I j J f F k K : ℤ) : Row :=
  ⟨⟨⟨b,C⟩,⟨h,H⟩,⟨a,I⟩,⟨j,J⟩,⟨f,F⟩⟩,k,K⟩

def coefficient : ℚ := 7561552812809/9000000000000

structure Batch where
  third : Bool
  angle : Bool
  rows : List Row

def rowOK (third angle : Bool) (r : Row) : Bool :=
  pass r.B angle r.k r.K && FiveSpectral.targetCheck r.B third coefficient r.K

def batchOK (b : Batch) : Bool := b.rows.all (rowOK b.third b.angle)
def slabOK (s : List Batch) : Bool := s.all batchOK

def countAngle (side : Bool) (s : List Batch) : Nat := (s.map (fun b => if b.angle=side then b.rows.length else 0)).sum

end VolumePaper.PairEnd.FiveGroupedAnalytic.Selected
