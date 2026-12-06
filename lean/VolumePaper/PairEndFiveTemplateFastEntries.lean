import VolumePaper.PairEndFiveTemplateFastRaw

namespace VolumePaper.PairEnd.FiveTemplateFast

structure Entry where
  deck : List (Five ℤ)
  rows : List (Ten ℤ)
  weights : rows=weightRows (rawProduct deck)
  nonzero : valid deck=true

end VolumePaper.PairEnd.FiveTemplateFast
