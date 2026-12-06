import VolumePaper.PairEndSixCachedReplay
import VolumePaper.PairEndSixCoverDeck

namespace VolumePaper.PairEnd.SixExplicitCore
open Matrix

/-- Primitive weight rows for archive deck 51. Each row is multiplied
by its own positive common divisor in the checked certificate below. -/
def sixArchive51Rows : Fin 6→SixWeightRow := ![
  ⟨13428714816,[⟨0,3,46225⟩,⟨1,3,228⟩,⟨2,3,18128⟩]⟩,
  ⟨13428714816,[⟨0,4,4900⟩,⟨1,4,41553⟩,⟨2,4,18128⟩]⟩,
  ⟨13428714816,[⟨0,5,13456⟩,⟨1,5,22800⟩,⟨2,5,28325⟩]⟩,
  ⟨3357178704,[⟨0,1,28325⟩,⟨0,2,22800⟩,⟨0,3,4900⟩,⟨0,4,46225⟩,⟨1,2,13456⟩,
    ⟨1,3,41553⟩,⟨1,4,228⟩,⟨2,3,18128⟩,⟨2,4,18128⟩,⟨3,4,64581⟩]⟩,
  ⟨3357178704,[⟨0,1,18128⟩,⟨0,2,41553⟩,⟨0,3,13456⟩,⟨0,5,46225⟩,⟨1,2,4900⟩,
    ⟨1,3,22800⟩,⟨1,5,228⟩,⟨2,3,28325⟩,⟨2,5,18128⟩,⟨3,5,64581⟩]⟩,
  ⟨3357178704,[⟨0,1,18128⟩,⟨0,2,228⟩,⟨0,4,13456⟩,⟨0,5,4900⟩,⟨1,2,46225⟩,
    ⟨1,4,22800⟩,⟨1,5,41553⟩,⟨2,4,28325⟩,⟨2,5,18128⟩,⟨4,5,64581⟩]⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixArchive51_valid : SixWeightCacheValid sixArchive51Rows (Data.decks 51) := by decide +kernel

theorem sixArchive51_checked (B : FiveSpectral.Box) (K : ℤ)
    (p : sixCachedSigns B sixArchive51Rows K=true) : integerSixSigns B (Data.decks 51) K :=
  sixCachedSigns_sound B (Data.decks 51) sixArchive51Rows K sixArchive51_valid p

#print axioms sixArchive51_checked
end VolumePaper.PairEnd.SixExplicitCore
