import VolumePaper.PairEndFiveTemplateFastCatalog

namespace VolumePaper.PairEnd.FiveTemplateFast
open FiveGroupedAnalytic.Raw

structure Batch where
  trained : Bool
  idx : Nat
  rows : List Box

def box (b C h H a I j J f F : ℤ) : Box :=
  ⟨⟨b,C⟩,⟨h,H⟩,⟨a,I⟩,⟨j,J⟩,⟨f,F⟩⟩

def batchOK (b : Batch) : Bool :=
  b.rows.all (fun r => checkRaw r b.trained b.idx 7561552812809 9000000000000)

end VolumePaper.PairEnd.FiveTemplateFast
