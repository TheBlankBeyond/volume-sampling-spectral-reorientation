import VolumePaper.PairEndSixFastCert00Part0000

namespace VolumePaper.PairEnd.SixExplicitCore.Data
open Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fastRoot00 : sixCachedTree decks certifiedSixDeck (slab 100000000 250000000) f00t0=true :=
  sixCachedTree_at_eq decks certifiedSixDeck (⟨⟨100000000,250000000,0,1000000000,0,1000000000,0,1000000000⟩,0,1000000000⟩) (slab 100000000 250000000) f00t0 rfl f00t0OK

end VolumePaper.PairEnd.SixExplicitCore.Data
