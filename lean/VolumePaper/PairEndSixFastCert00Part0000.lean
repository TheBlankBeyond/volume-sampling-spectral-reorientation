import VolumePaper.PairEndSixCachedTree
import VolumePaper.PairEndSixCachedDeck
import VolumePaper.PairEndKernelBoolean

namespace VolumePaper.PairEnd.SixExplicitCore.Data
open Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def f00t0 : CoverTree := (.branch (.some .h) (.branch (.some .h) (.branch (.some .b) (.existing .empty) (.branch (.some .h) (.existing (.ordinary .soules)) (.existing (.ordinary .soules)))) (.branch (.some .b) (.existing .empty) (.existing (.ordinary .soules)))) (.branch (.some .h) (.branch (.some .b) (.existing .empty) (.existing (.ordinary .prefix3))) (.branch (.some .b) (.existing .empty) (.existing (.ordinary .prefix3)))))
theorem f00t0OK : sixCachedTree decks certifiedSixDeck (⟨⟨100000000,250000000,0,1000000000,0,1000000000,0,1000000000⟩,0,1000000000⟩) f00t0=true := by kernel_true

end VolumePaper.PairEnd.SixExplicitCore.Data
