import VolumePaper.PairEndSixCachedTree
import VolumePaper.PairEndSixCoverDeck

namespace VolumePaper.PairEnd.SixExplicitCore.Data
open Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def sixArchive71Rows : Fin 6→SixWeightRow := ![
  ⟨1173382848,[⟨0,3,432⟩,⟨1,3,19⟩,⟨2,3,176⟩]⟩,
  ⟨1173382848,[⟨0,4,147⟩,⟨1,4,304⟩,⟨2,4,176⟩]⟩,
  ⟨1173382848,[⟨0,5,48⟩,⟨1,5,304⟩,⟨2,5,275⟩]⟩,
  ⟨293345712,[⟨0,1,275⟩,⟨0,2,304⟩,⟨0,3,147⟩,⟨0,4,432⟩,⟨1,2,48⟩,⟨1,3,304⟩,⟨1,4,19⟩,⟨2,3,176⟩,⟨2,4,176⟩,⟨3,4,627⟩]⟩,
  ⟨293345712,[⟨0,1,176⟩,⟨0,2,304⟩,⟨0,3,48⟩,⟨0,5,432⟩,⟨1,2,147⟩,⟨1,3,304⟩,⟨1,5,19⟩,⟨2,3,275⟩,⟨2,5,176⟩,⟨3,5,627⟩]⟩,
  ⟨293345712,[⟨0,1,176⟩,⟨0,2,19⟩,⟨0,4,48⟩,⟨0,5,147⟩,⟨1,2,432⟩,⟨1,4,304⟩,⟨1,5,304⟩,⟨2,4,275⟩,⟨2,5,176⟩,⟨4,5,627⟩]⟩]

private theorem proof71 : SixCacheGram (decks 71) ∧ SixWeightCacheValid sixArchive71Rows (decks 71) := by decide +kernel

private def frame71 : CertifiedSixFrame (decks 71) := ⟨sixArchive71Rows,proof71.1,proof71.2⟩

private def sixArchive74Rows : Fin 6→SixWeightRow := ![
  ⟨412224,[⟨0,3,912⟩,⟨1,3,3721⟩,⟨2,3,1808⟩]⟩,
  ⟨412224,[⟨0,4,4617⟩,⟨1,4,16⟩,⟨2,4,1808⟩]⟩,
  ⟨412224,[⟨0,5,912⟩,⟨1,5,2704⟩,⟨2,5,2825⟩]⟩,
  ⟨103056,[⟨0,1,2825⟩,⟨0,2,2704⟩,⟨0,3,4617⟩,⟨0,4,912⟩,⟨1,2,912⟩,⟨1,3,16⟩,⟨1,4,3721⟩,⟨2,3,1808⟩,⟨2,4,1808⟩,⟨3,4,6441⟩]⟩,
  ⟨103056,[⟨0,1,1808⟩,⟨0,2,16⟩,⟨0,3,912⟩,⟨0,5,912⟩,⟨1,2,4617⟩,⟨1,3,2704⟩,⟨1,5,3721⟩,⟨2,3,2825⟩,⟨2,5,1808⟩,⟨3,5,6441⟩]⟩,
  ⟨103056,[⟨0,1,1808⟩,⟨0,2,3721⟩,⟨0,4,912⟩,⟨0,5,4617⟩,⟨1,2,912⟩,⟨1,4,2704⟩,⟨1,5,16⟩,⟨2,4,2825⟩,⟨2,5,1808⟩,⟨4,5,6441⟩]⟩]

private theorem proof74 : SixCacheGram (decks 74) ∧ SixWeightCacheValid sixArchive74Rows (decks 74) := by decide +kernel

private def frame74 : CertifiedSixFrame (decks 74) := ⟨sixArchive74Rows,proof74.1,proof74.2⟩

private def sixArchive75Rows : Fin 6→SixWeightRow := ![
  ⟨4133184,[⟨0,3,228⟩,⟨1,3,46225⟩,⟨2,3,18128⟩]⟩,
  ⟨4133184,[⟨0,4,41553⟩,⟨1,4,4900⟩,⟨2,4,18128⟩]⟩,
  ⟨4133184,[⟨0,5,22800⟩,⟨1,5,13456⟩,⟨2,5,28325⟩]⟩,
  ⟨1033296,[⟨0,1,28325⟩,⟨0,2,13456⟩,⟨0,3,41553⟩,⟨0,4,228⟩,⟨1,2,22800⟩,⟨1,3,4900⟩,⟨1,4,46225⟩,⟨2,3,18128⟩,⟨2,4,18128⟩,⟨3,4,64581⟩]⟩,
  ⟨1033296,[⟨0,1,18128⟩,⟨0,2,4900⟩,⟨0,3,22800⟩,⟨0,5,228⟩,⟨1,2,41553⟩,⟨1,3,13456⟩,⟨1,5,46225⟩,⟨2,3,28325⟩,⟨2,5,18128⟩,⟨3,5,64581⟩]⟩,
  ⟨1033296,[⟨0,1,18128⟩,⟨0,2,46225⟩,⟨0,4,22800⟩,⟨0,5,41553⟩,⟨1,2,228⟩,⟨1,4,13456⟩,⟨1,5,4900⟩,⟨2,4,28325⟩,⟨2,5,18128⟩,⟨4,5,64581⟩]⟩]

private theorem proof75 : SixCacheGram (decks 75) ∧ SixWeightCacheValid sixArchive75Rows (decks 75) := by decide +kernel

private def frame75 : CertifiedSixFrame (decks 75) := ⟨sixArchive75Rows,proof75.1,proof75.2⟩

private def sixArchive76Rows : Fin 6→SixWeightRow := ![
  ⟨6132288,[⟨1,3,41⟩,⟨2,3,16⟩]⟩,
  ⟨149568,[⟨0,4,1425⟩,⟨1,4,256⟩,⟨2,4,656⟩]⟩,
  ⟨149568,[⟨0,5,912⟩,⟨1,5,400⟩,⟨2,5,1025⟩]⟩,
  ⟨37392,[⟨0,1,1025⟩,⟨0,2,400⟩,⟨0,3,1425⟩,⟨1,2,912⟩,⟨1,3,256⟩,⟨1,4,1681⟩,⟨2,3,656⟩,⟨2,4,656⟩,⟨3,4,2337⟩]⟩,
  ⟨37392,[⟨0,1,656⟩,⟨0,2,256⟩,⟨0,3,912⟩,⟨1,2,1425⟩,⟨1,3,400⟩,⟨1,5,1681⟩,⟨2,3,1025⟩,⟨2,5,656⟩,⟨3,5,2337⟩]⟩,
  ⟨37392,[⟨0,1,656⟩,⟨0,2,1681⟩,⟨0,4,912⟩,⟨0,5,1425⟩,⟨1,4,400⟩,⟨1,5,256⟩,⟨2,4,1025⟩,⟨2,5,656⟩,⟨4,5,2337⟩]⟩]

private theorem proof76 : SixCacheGram (decks 76) ∧ SixWeightCacheValid sixArchive76Rows (decks 76) := by decide +kernel

private def frame76 : CertifiedSixFrame (decks 76) := ⟨sixArchive76Rows,proof76.1,proof76.2⟩

private def sixArchive77Rows : Fin 6→SixWeightRow := ![
  ⟨361152,[⟨0,3,19⟩,⟨1,3,432⟩,⟨2,3,176⟩]⟩,
  ⟨361152,[⟨0,4,304⟩,⟨1,4,147⟩,⟨2,4,176⟩]⟩,
  ⟨361152,[⟨0,5,304⟩,⟨1,5,48⟩,⟨2,5,275⟩]⟩,
  ⟨90288,[⟨0,1,275⟩,⟨0,2,48⟩,⟨0,3,304⟩,⟨0,4,19⟩,⟨1,2,304⟩,⟨1,3,147⟩,⟨1,4,432⟩,⟨2,3,176⟩,⟨2,4,176⟩,⟨3,4,627⟩]⟩,
  ⟨90288,[⟨0,1,176⟩,⟨0,2,147⟩,⟨0,3,304⟩,⟨0,5,19⟩,⟨1,2,304⟩,⟨1,3,48⟩,⟨1,5,432⟩,⟨2,3,275⟩,⟨2,5,176⟩,⟨3,5,627⟩]⟩,
  ⟨90288,[⟨0,1,176⟩,⟨0,2,432⟩,⟨0,4,304⟩,⟨0,5,304⟩,⟨1,2,19⟩,⟨1,4,48⟩,⟨1,5,147⟩,⟨2,4,275⟩,⟨2,5,176⟩,⟨4,5,627⟩]⟩]

private theorem proof77 : SixCacheGram (decks 77) ∧ SixWeightCacheValid sixArchive77Rows (decks 77) := by decide +kernel

private def frame77 : CertifiedSixFrame (decks 77) := ⟨sixArchive77Rows,proof77.1,proof77.2⟩

private def sixArchive78Rows : Fin 6→SixWeightRow := ![
  ⟨1243968,[⟨0,3,57⟩,⟨1,3,13924⟩,⟨2,3,5456⟩]⟩,
  ⟨1243968,[⟨0,4,11172⟩,⟨1,4,2809⟩,⟨2,4,5456⟩]⟩,
  ⟨1243968,[⟨0,5,8208⟩,⟨1,5,2704⟩,⟨2,5,8525⟩]⟩,
  ⟨310992,[⟨0,1,8525⟩,⟨0,2,2704⟩,⟨0,3,11172⟩,⟨0,4,57⟩,⟨1,2,8208⟩,⟨1,3,2809⟩,⟨1,4,13924⟩,⟨2,3,5456⟩,⟨2,4,5456⟩,⟨3,4,19437⟩]⟩,
  ⟨310992,[⟨0,1,5456⟩,⟨0,2,2809⟩,⟨0,3,8208⟩,⟨0,5,57⟩,⟨1,2,11172⟩,⟨1,3,2704⟩,⟨1,5,13924⟩,⟨2,3,8525⟩,⟨2,5,5456⟩,⟨3,5,19437⟩]⟩,
  ⟨310992,[⟨0,1,5456⟩,⟨0,2,13924⟩,⟨0,4,8208⟩,⟨0,5,11172⟩,⟨1,2,57⟩,⟨1,4,2704⟩,⟨1,5,2809⟩,⟨2,4,8525⟩,⟨2,5,5456⟩,⟨4,5,19437⟩]⟩]

private theorem proof78 : SixCacheGram (decks 78) ∧ SixWeightCacheValid sixArchive78Rows (decks 78) := by decide +kernel

private def frame78 : CertifiedSixFrame (decks 78) := ⟨sixArchive78Rows,proof78.1,proof78.2⟩

private def sixArchive79Rows : Fin 6→SixWeightRow := ![
  ⟨1156416,[⟨0,3,228⟩,⟨1,3,12769⟩,⟨2,3,5072⟩]⟩,
  ⟨1156416,[⟨0,4,9633⟩,⟨1,4,3364⟩,⟨2,4,5072⟩]⟩,
  ⟨1156416,[⟨0,5,8208⟩,⟨1,5,1936⟩,⟨2,5,7925⟩]⟩,
  ⟨289104,[⟨0,1,7925⟩,⟨0,2,1936⟩,⟨0,3,9633⟩,⟨0,4,228⟩,⟨1,2,8208⟩,⟨1,3,3364⟩,⟨1,4,12769⟩,⟨2,3,5072⟩,⟨2,4,5072⟩,⟨3,4,18069⟩]⟩,
  ⟨289104,[⟨0,1,5072⟩,⟨0,2,3364⟩,⟨0,3,8208⟩,⟨0,5,228⟩,⟨1,2,9633⟩,⟨1,3,1936⟩,⟨1,5,12769⟩,⟨2,3,7925⟩,⟨2,5,5072⟩,⟨3,5,18069⟩]⟩,
  ⟨289104,[⟨0,1,5072⟩,⟨0,2,12769⟩,⟨0,4,8208⟩,⟨0,5,9633⟩,⟨1,2,228⟩,⟨1,4,1936⟩,⟨1,5,3364⟩,⟨2,4,7925⟩,⟨2,5,5072⟩,⟨4,5,18069⟩]⟩]

private theorem proof79 : SixCacheGram (decks 79) ∧ SixWeightCacheValid sixArchive79Rows (decks 79) := by decide +kernel

private def frame79 : CertifiedSixFrame (decks 79) := ⟨sixArchive79Rows,proof79.1,proof79.2⟩

private def sixArchive80Rows : Fin 6→SixWeightRow := ![
  ⟨445056,[⟨0,3,513⟩,⟨1,3,4489⟩,⟨2,3,1952⟩]⟩,
  ⟨445056,[⟨0,4,2793⟩,⟨1,4,2209⟩,⟨2,4,1952⟩]⟩,
  ⟨890112,[⟨0,5,1824⟩,⟨1,5,128⟩,⟨2,5,1525⟩]⟩,
  ⟨111264,[⟨0,1,3050⟩,⟨0,2,256⟩,⟨0,3,2793⟩,⟨0,4,513⟩,⟨1,2,3648⟩,⟨1,3,2209⟩,⟨1,4,4489⟩,⟨2,3,1952⟩,⟨2,4,1952⟩,⟨3,4,6954⟩]⟩,
  ⟨111264,[⟨0,1,1952⟩,⟨0,2,2209⟩,⟨0,3,3648⟩,⟨0,5,513⟩,⟨1,2,2793⟩,⟨1,3,256⟩,⟨1,5,4489⟩,⟨2,3,3050⟩,⟨2,5,1952⟩,⟨3,5,6954⟩]⟩,
  ⟨111264,[⟨0,1,1952⟩,⟨0,2,4489⟩,⟨0,4,3648⟩,⟨0,5,2793⟩,⟨1,2,513⟩,⟨1,4,256⟩,⟨1,5,2209⟩,⟨2,4,3050⟩,⟨2,5,1952⟩,⟨4,5,6954⟩]⟩]

private theorem proof80 : SixCacheGram (decks 80) ∧ SixWeightCacheValid sixArchive80Rows (decks 80) := by decide +kernel

private def frame80 : CertifiedSixFrame (decks 80) := ⟨sixArchive80Rows,proof80.1,proof80.2⟩

private def sixArchive82Rows : Fin 6→SixWeightRow := ![
  ⟨361152,[⟨0,3,304⟩,⟨1,3,147⟩,⟨2,3,176⟩]⟩,
  ⟨361152,[⟨0,4,19⟩,⟨1,4,432⟩,⟨2,4,176⟩]⟩,
  ⟨361152,[⟨0,5,304⟩,⟨1,5,48⟩,⟨2,5,275⟩]⟩,
  ⟨90288,[⟨0,1,275⟩,⟨0,2,48⟩,⟨0,3,19⟩,⟨0,4,304⟩,⟨1,2,304⟩,⟨1,3,432⟩,⟨1,4,147⟩,⟨2,3,176⟩,⟨2,4,176⟩,⟨3,4,627⟩]⟩,
  ⟨90288,[⟨0,1,176⟩,⟨0,2,432⟩,⟨0,3,304⟩,⟨0,5,304⟩,⟨1,2,19⟩,⟨1,3,48⟩,⟨1,5,147⟩,⟨2,3,275⟩,⟨2,5,176⟩,⟨3,5,627⟩]⟩,
  ⟨90288,[⟨0,1,176⟩,⟨0,2,147⟩,⟨0,4,304⟩,⟨0,5,19⟩,⟨1,2,304⟩,⟨1,4,48⟩,⟨1,5,432⟩,⟨2,4,275⟩,⟨2,5,176⟩,⟨4,5,627⟩]⟩]

private theorem proof82 : SixCacheGram (decks 82) ∧ SixWeightCacheValid sixArchive82Rows (decks 82) := by decide +kernel

private def frame82 : CertifiedSixFrame (decks 82) := ⟨sixArchive82Rows,proof82.1,proof82.2⟩

private def sixArchive84Rows : Fin 6→SixWeightRow := ![
  ⟨149568,[⟨0,3,1425⟩,⟨1,3,256⟩,⟨2,3,656⟩]⟩,
  ⟨6132288,[⟨1,4,41⟩,⟨2,4,16⟩]⟩,
  ⟨149568,[⟨0,5,912⟩,⟨1,5,400⟩,⟨2,5,1025⟩]⟩,
  ⟨37392,[⟨0,1,1025⟩,⟨0,2,400⟩,⟨0,4,1425⟩,⟨1,2,912⟩,⟨1,3,1681⟩,⟨1,4,256⟩,⟨2,3,656⟩,⟨2,4,656⟩,⟨3,4,2337⟩]⟩,
  ⟨37392,[⟨0,1,656⟩,⟨0,2,1681⟩,⟨0,3,912⟩,⟨0,5,1425⟩,⟨1,3,400⟩,⟨1,5,256⟩,⟨2,3,1025⟩,⟨2,5,656⟩,⟨3,5,2337⟩]⟩,
  ⟨37392,[⟨0,1,656⟩,⟨0,2,256⟩,⟨0,4,912⟩,⟨1,2,1425⟩,⟨1,4,400⟩,⟨1,5,1681⟩,⟨2,4,1025⟩,⟨2,5,656⟩,⟨4,5,2337⟩]⟩]

private theorem proof84 : SixCacheGram (decks 84) ∧ SixWeightCacheValid sixArchive84Rows (decks 84) := by decide +kernel

private def frame84 : CertifiedSixFrame (decks 84) := ⟨sixArchive84Rows,proof84.1,proof84.2⟩

private def sixArchive86Rows : Fin 6→SixWeightRow := ![
  ⟨445056,[⟨0,3,2793⟩,⟨1,3,2209⟩,⟨2,3,1952⟩]⟩,
  ⟨445056,[⟨0,4,513⟩,⟨1,4,4489⟩,⟨2,4,1952⟩]⟩,
  ⟨890112,[⟨0,5,1824⟩,⟨1,5,128⟩,⟨2,5,1525⟩]⟩,
  ⟨111264,[⟨0,1,3050⟩,⟨0,2,256⟩,⟨0,3,513⟩,⟨0,4,2793⟩,⟨1,2,3648⟩,⟨1,3,4489⟩,⟨1,4,2209⟩,⟨2,3,1952⟩,⟨2,4,1952⟩,⟨3,4,6954⟩]⟩,
  ⟨111264,[⟨0,1,1952⟩,⟨0,2,4489⟩,⟨0,3,3648⟩,⟨0,5,2793⟩,⟨1,2,513⟩,⟨1,3,256⟩,⟨1,5,2209⟩,⟨2,3,3050⟩,⟨2,5,1952⟩,⟨3,5,6954⟩]⟩,
  ⟨111264,[⟨0,1,1952⟩,⟨0,2,2209⟩,⟨0,4,3648⟩,⟨0,5,513⟩,⟨1,2,2793⟩,⟨1,4,256⟩,⟨1,5,4489⟩,⟨2,4,3050⟩,⟨2,5,1952⟩,⟨4,5,6954⟩]⟩]

private theorem proof86 : SixCacheGram (decks 86) ∧ SixWeightCacheValid sixArchive86Rows (decks 86) := by decide +kernel

private def frame86 : CertifiedSixFrame (decks 86) := ⟨sixArchive86Rows,proof86.1,proof86.2⟩

private def sixArchive87Rows : Fin 6→SixWeightRow := ![
  ⟨937536,[⟨0,3,2793⟩,⟨1,3,7744⟩,⟨2,3,4112⟩]⟩,
  ⟨937536,[⟨0,4,3648⟩,⟨1,4,6889⟩,⟨2,4,4112⟩]⟩,
  ⟨937536,[⟨0,5,8208⟩,⟨1,5,16⟩,⟨2,5,6425⟩]⟩,
  ⟨234384,[⟨0,1,6425⟩,⟨0,2,16⟩,⟨0,3,3648⟩,⟨0,4,2793⟩,⟨1,2,8208⟩,⟨1,3,6889⟩,⟨1,4,7744⟩,⟨2,3,4112⟩,⟨2,4,4112⟩,⟨3,4,14649⟩]⟩,
  ⟨234384,[⟨0,1,4112⟩,⟨0,2,6889⟩,⟨0,3,8208⟩,⟨0,5,2793⟩,⟨1,2,3648⟩,⟨1,3,16⟩,⟨1,5,7744⟩,⟨2,3,6425⟩,⟨2,5,4112⟩,⟨3,5,14649⟩]⟩,
  ⟨234384,[⟨0,1,4112⟩,⟨0,2,7744⟩,⟨0,4,8208⟩,⟨0,5,3648⟩,⟨1,2,2793⟩,⟨1,4,16⟩,⟨1,5,6889⟩,⟨2,4,6425⟩,⟨2,5,4112⟩,⟨4,5,14649⟩]⟩]

private theorem proof87 : SixCacheGram (decks 87) ∧ SixWeightCacheValid sixArchive87Rows (decks 87) := by decide +kernel

private def frame87 : CertifiedSixFrame (decks 87) := ⟨sixArchive87Rows,proof87.1,proof87.2⟩

private def sixArchive89Rows : Fin 6→SixWeightRow := ![
  ⟨937536,[⟨0,3,3648⟩,⟨1,3,6889⟩,⟨2,3,4112⟩]⟩,
  ⟨937536,[⟨0,4,2793⟩,⟨1,4,7744⟩,⟨2,4,4112⟩]⟩,
  ⟨937536,[⟨0,5,8208⟩,⟨1,5,16⟩,⟨2,5,6425⟩]⟩,
  ⟨234384,[⟨0,1,6425⟩,⟨0,2,16⟩,⟨0,3,2793⟩,⟨0,4,3648⟩,⟨1,2,8208⟩,⟨1,3,7744⟩,⟨1,4,6889⟩,⟨2,3,4112⟩,⟨2,4,4112⟩,⟨3,4,14649⟩]⟩,
  ⟨234384,[⟨0,1,4112⟩,⟨0,2,7744⟩,⟨0,3,8208⟩,⟨0,5,3648⟩,⟨1,2,2793⟩,⟨1,3,16⟩,⟨1,5,6889⟩,⟨2,3,6425⟩,⟨2,5,4112⟩,⟨3,5,14649⟩]⟩,
  ⟨234384,[⟨0,1,4112⟩,⟨0,2,6889⟩,⟨0,4,8208⟩,⟨0,5,2793⟩,⟨1,2,3648⟩,⟨1,4,16⟩,⟨1,5,7744⟩,⟨2,4,6425⟩,⟨2,5,4112⟩,⟨4,5,14649⟩]⟩]

private theorem proof89 : SixCacheGram (decks 89) ∧ SixWeightCacheValid sixArchive89Rows (decks 89) := by decide +kernel

private def frame89 : CertifiedSixFrame (decks 89) := ⟨sixArchive89Rows,proof89.1,proof89.2⟩

private def sixArchive90Rows : Fin 6→SixWeightRow := ![
  ⟨412224,[⟨0,3,4617⟩,⟨1,3,16⟩,⟨2,3,1808⟩]⟩,
  ⟨412224,[⟨0,4,912⟩,⟨1,4,3721⟩,⟨2,4,1808⟩]⟩,
  ⟨412224,[⟨0,5,912⟩,⟨1,5,2704⟩,⟨2,5,2825⟩]⟩,
  ⟨103056,[⟨0,1,2825⟩,⟨0,2,2704⟩,⟨0,3,912⟩,⟨0,4,4617⟩,⟨1,2,912⟩,⟨1,3,3721⟩,⟨1,4,16⟩,⟨2,3,1808⟩,⟨2,4,1808⟩,⟨3,4,6441⟩]⟩,
  ⟨103056,[⟨0,1,1808⟩,⟨0,2,3721⟩,⟨0,3,912⟩,⟨0,5,4617⟩,⟨1,2,912⟩,⟨1,3,2704⟩,⟨1,5,16⟩,⟨2,3,2825⟩,⟨2,5,1808⟩,⟨3,5,6441⟩]⟩,
  ⟨103056,[⟨0,1,1808⟩,⟨0,2,16⟩,⟨0,4,912⟩,⟨0,5,912⟩,⟨1,2,4617⟩,⟨1,4,2704⟩,⟨1,5,3721⟩,⟨2,4,2825⟩,⟨2,5,1808⟩,⟨4,5,6441⟩]⟩]

private theorem proof90 : SixCacheGram (decks 90) ∧ SixWeightCacheValid sixArchive90Rows (decks 90) := by decide +kernel

private def frame90 : CertifiedSixFrame (decks 90) := ⟨sixArchive90Rows,proof90.1,proof90.2⟩

private def sixArchive92Rows : Fin 6→SixWeightRow := ![
  ⟨1156416,[⟨0,3,9633⟩,⟨1,3,3364⟩,⟨2,3,5072⟩]⟩,
  ⟨1156416,[⟨0,4,228⟩,⟨1,4,12769⟩,⟨2,4,5072⟩]⟩,
  ⟨1156416,[⟨0,5,8208⟩,⟨1,5,1936⟩,⟨2,5,7925⟩]⟩,
  ⟨289104,[⟨0,1,7925⟩,⟨0,2,1936⟩,⟨0,3,228⟩,⟨0,4,9633⟩,⟨1,2,8208⟩,⟨1,3,12769⟩,⟨1,4,3364⟩,⟨2,3,5072⟩,⟨2,4,5072⟩,⟨3,4,18069⟩]⟩,
  ⟨289104,[⟨0,1,5072⟩,⟨0,2,12769⟩,⟨0,3,8208⟩,⟨0,5,9633⟩,⟨1,2,228⟩,⟨1,3,1936⟩,⟨1,5,3364⟩,⟨2,3,7925⟩,⟨2,5,5072⟩,⟨3,5,18069⟩]⟩,
  ⟨289104,[⟨0,1,5072⟩,⟨0,2,3364⟩,⟨0,4,8208⟩,⟨0,5,228⟩,⟨1,2,9633⟩,⟨1,4,1936⟩,⟨1,5,12769⟩,⟨2,4,7925⟩,⟨2,5,5072⟩,⟨4,5,18069⟩]⟩]

private theorem proof92 : SixCacheGram (decks 92) ∧ SixWeightCacheValid sixArchive92Rows (decks 92) := by decide +kernel

private def frame92 : CertifiedSixFrame (decks 92) := ⟨sixArchive92Rows,proof92.1,proof92.2⟩

private def sixArchive93Rows : Fin 6→SixWeightRow := ![
  ⟨1243968,[⟨0,3,11172⟩,⟨1,3,2809⟩,⟨2,3,5456⟩]⟩,
  ⟨1243968,[⟨0,4,57⟩,⟨1,4,13924⟩,⟨2,4,5456⟩]⟩,
  ⟨1243968,[⟨0,5,8208⟩,⟨1,5,2704⟩,⟨2,5,8525⟩]⟩,
  ⟨310992,[⟨0,1,8525⟩,⟨0,2,2704⟩,⟨0,3,57⟩,⟨0,4,11172⟩,⟨1,2,8208⟩,⟨1,3,13924⟩,⟨1,4,2809⟩,⟨2,3,5456⟩,⟨2,4,5456⟩,⟨3,4,19437⟩]⟩,
  ⟨310992,[⟨0,1,5456⟩,⟨0,2,13924⟩,⟨0,3,8208⟩,⟨0,5,11172⟩,⟨1,2,57⟩,⟨1,3,2704⟩,⟨1,5,2809⟩,⟨2,3,8525⟩,⟨2,5,5456⟩,⟨3,5,19437⟩]⟩,
  ⟨310992,[⟨0,1,5456⟩,⟨0,2,2809⟩,⟨0,4,8208⟩,⟨0,5,57⟩,⟨1,2,11172⟩,⟨1,4,2704⟩,⟨1,5,13924⟩,⟨2,4,8525⟩,⟨2,5,5456⟩,⟨4,5,19437⟩]⟩]

private theorem proof93 : SixCacheGram (decks 93) ∧ SixWeightCacheValid sixArchive93Rows (decks 93) := by decide +kernel

private def frame93 : CertifiedSixFrame (decks 93) := ⟨sixArchive93Rows,proof93.1,proof93.2⟩

private def sixArchive94Rows : Fin 6→SixWeightRow := ![
  ⟨7846848,[⟨0,3,3724⟩,⟨1,3,6075⟩,⟨2,3,3824⟩]⟩,
  ⟨7846848,[⟨0,4,2299⟩,⟨1,4,7500⟩,⟨2,4,3824⟩]⟩,
  ⟨7846848,[⟨0,5,7600⟩,⟨1,5,48⟩,⟨2,5,5975⟩]⟩,
  ⟨1961712,[⟨0,1,5975⟩,⟨0,2,48⟩,⟨0,3,2299⟩,⟨0,4,3724⟩,⟨1,2,7600⟩,⟨1,3,7500⟩,⟨1,4,6075⟩,⟨2,3,3824⟩,⟨2,4,3824⟩,⟨3,4,13623⟩]⟩,
  ⟨1961712,[⟨0,1,3824⟩,⟨0,2,7500⟩,⟨0,3,7600⟩,⟨0,5,3724⟩,⟨1,2,2299⟩,⟨1,3,48⟩,⟨1,5,6075⟩,⟨2,3,5975⟩,⟨2,5,3824⟩,⟨3,5,13623⟩]⟩,
  ⟨1961712,[⟨0,1,3824⟩,⟨0,2,6075⟩,⟨0,4,7600⟩,⟨0,5,2299⟩,⟨1,2,3724⟩,⟨1,4,48⟩,⟨1,5,7500⟩,⟨2,4,5975⟩,⟨2,5,3824⟩,⟨4,5,13623⟩]⟩]

private theorem proof94 : SixCacheGram (decks 94) ∧ SixWeightCacheValid sixArchive94Rows (decks 94) := by decide +kernel

private def frame94 : CertifiedSixFrame (decks 94) := ⟨sixArchive94Rows,proof94.1,proof94.2⟩

private def sixArchive95Rows : Fin 6→SixWeightRow := ![
  ⟨1845888,[⟨0,3,12825⟩,⟨1,3,7921⟩,⟨2,3,8096⟩]⟩,
  ⟨1845888,[⟨0,4,1425⟩,⟨1,4,19321⟩,⟨2,4,8096⟩]⟩,
  ⟨3691776,[⟨0,5,7296⟩,⟨1,5,800⟩,⟨2,5,6325⟩]⟩,
  ⟨461472,[⟨0,1,12650⟩,⟨0,2,1600⟩,⟨0,3,1425⟩,⟨0,4,12825⟩,⟨1,2,14592⟩,⟨1,3,19321⟩,⟨1,4,7921⟩,⟨2,3,8096⟩,⟨2,4,8096⟩,⟨3,4,28842⟩]⟩,
  ⟨461472,[⟨0,1,8096⟩,⟨0,2,19321⟩,⟨0,3,14592⟩,⟨0,5,12825⟩,⟨1,2,1425⟩,⟨1,3,1600⟩,⟨1,5,7921⟩,⟨2,3,12650⟩,⟨2,5,8096⟩,⟨3,5,28842⟩]⟩,
  ⟨461472,[⟨0,1,8096⟩,⟨0,2,7921⟩,⟨0,4,14592⟩,⟨0,5,1425⟩,⟨1,2,12825⟩,⟨1,4,1600⟩,⟨1,5,19321⟩,⟨2,4,12650⟩,⟨2,5,8096⟩,⟨4,5,28842⟩]⟩]

private theorem proof95 : SixCacheGram (decks 95) ∧ SixWeightCacheValid sixArchive95Rows (decks 95) := by decide +kernel

private def frame95 : CertifiedSixFrame (decks 95) := ⟨sixArchive95Rows,proof95.1,proof95.2⟩

private def sixArchive96Rows : Fin 6→SixWeightRow := ![
  ⟨2020992,[⟨0,3,16473⟩,⟨1,3,6241⟩,⟨2,3,8864⟩]⟩,
  ⟨2020992,[⟨0,4,513⟩,⟨1,4,22201⟩,⟨2,4,8864⟩]⟩,
  ⟨4041984,[⟨0,5,7296⟩,⟨1,5,1568⟩,⟨2,5,6925⟩]⟩,
  ⟨505248,[⟨0,1,13850⟩,⟨0,2,3136⟩,⟨0,3,513⟩,⟨0,4,16473⟩,⟨1,2,14592⟩,⟨1,3,22201⟩,⟨1,4,6241⟩,⟨2,3,8864⟩,⟨2,4,8864⟩,⟨3,4,31578⟩]⟩,
  ⟨505248,[⟨0,1,8864⟩,⟨0,2,22201⟩,⟨0,3,14592⟩,⟨0,5,16473⟩,⟨1,2,513⟩,⟨1,3,3136⟩,⟨1,5,6241⟩,⟨2,3,13850⟩,⟨2,5,8864⟩,⟨3,5,31578⟩]⟩,
  ⟨505248,[⟨0,1,8864⟩,⟨0,2,6241⟩,⟨0,4,14592⟩,⟨0,5,513⟩,⟨1,2,16473⟩,⟨1,4,3136⟩,⟨1,5,22201⟩,⟨2,4,13850⟩,⟨2,5,8864⟩,⟨4,5,31578⟩]⟩]

private theorem proof96 : SixCacheGram (decks 96) ∧ SixWeightCacheValid sixArchive96Rows (decks 96) := by decide +kernel

private def frame96 : CertifiedSixFrame (decks 96) := ⟨sixArchive96Rows,proof96.1,proof96.2⟩

private def sixArchive97Rows : Fin 6→SixWeightRow := ![
  ⟨2819904,[⟨0,3,18468⟩,⟨1,3,13225⟩,⟨2,3,12368⟩]⟩,
  ⟨2819904,[⟨0,4,2793⟩,⟨1,4,28900⟩,⟨2,4,12368⟩]⟩,
  ⟨2819904,[⟨0,5,22800⟩,⟨1,5,1936⟩,⟨2,5,19325⟩]⟩,
  ⟨704976,[⟨0,1,19325⟩,⟨0,2,1936⟩,⟨0,3,2793⟩,⟨0,4,18468⟩,⟨1,2,22800⟩,⟨1,3,28900⟩,⟨1,4,13225⟩,⟨2,3,12368⟩,⟨2,4,12368⟩,⟨3,4,44061⟩]⟩,
  ⟨704976,[⟨0,1,12368⟩,⟨0,2,28900⟩,⟨0,3,22800⟩,⟨0,5,18468⟩,⟨1,2,2793⟩,⟨1,3,1936⟩,⟨1,5,13225⟩,⟨2,3,19325⟩,⟨2,5,12368⟩,⟨3,5,44061⟩]⟩,
  ⟨704976,[⟨0,1,12368⟩,⟨0,2,13225⟩,⟨0,4,22800⟩,⟨0,5,2793⟩,⟨1,2,18468⟩,⟨1,4,1936⟩,⟨1,5,28900⟩,⟨2,4,19325⟩,⟨2,5,12368⟩,⟨4,5,44061⟩]⟩]

private theorem proof97 : SixCacheGram (decks 97) ∧ SixWeightCacheValid sixArchive97Rows (decks 97) := by decide +kernel

private def frame97 : CertifiedSixFrame (decks 97) := ⟨sixArchive97Rows,proof97.1,proof97.2⟩

private def sixArchive98Rows : Fin 6→SixWeightRow := ![
  ⟨4133184,[⟨0,3,41553⟩,⟨1,3,4900⟩,⟨2,3,18128⟩]⟩,
  ⟨4133184,[⟨0,4,228⟩,⟨1,4,46225⟩,⟨2,4,18128⟩]⟩,
  ⟨4133184,[⟨0,5,22800⟩,⟨1,5,13456⟩,⟨2,5,28325⟩]⟩,
  ⟨1033296,[⟨0,1,28325⟩,⟨0,2,13456⟩,⟨0,3,228⟩,⟨0,4,41553⟩,⟨1,2,22800⟩,⟨1,3,46225⟩,⟨1,4,4900⟩,⟨2,3,18128⟩,⟨2,4,18128⟩,⟨3,4,64581⟩]⟩,
  ⟨1033296,[⟨0,1,18128⟩,⟨0,2,46225⟩,⟨0,3,22800⟩,⟨0,5,41553⟩,⟨1,2,228⟩,⟨1,3,13456⟩,⟨1,5,4900⟩,⟨2,3,28325⟩,⟨2,5,18128⟩,⟨3,5,64581⟩]⟩,
  ⟨1033296,[⟨0,1,18128⟩,⟨0,2,4900⟩,⟨0,4,22800⟩,⟨0,5,228⟩,⟨1,2,41553⟩,⟨1,4,13456⟩,⟨1,5,46225⟩,⟨2,4,28325⟩,⟨2,5,18128⟩,⟨4,5,64581⟩]⟩]

private theorem proof98 : SixCacheGram (decks 98) ∧ SixWeightCacheValid sixArchive98Rows (decks 98) := by decide +kernel

private def frame98 : CertifiedSixFrame (decks 98) := ⟨sixArchive98Rows,proof98.1,proof98.2⟩

private def sixArchive99Rows : Fin 6→SixWeightRow := ![
  ⟨412224,[⟨0,3,912⟩,⟨1,3,3721⟩,⟨2,3,1808⟩]⟩,
  ⟨412224,[⟨0,4,912⟩,⟨1,4,2704⟩,⟨2,4,2825⟩]⟩,
  ⟨412224,[⟨0,5,4617⟩,⟨1,5,16⟩,⟨2,5,1808⟩]⟩,
  ⟨103056,[⟨0,1,1808⟩,⟨0,2,16⟩,⟨0,3,912⟩,⟨0,4,912⟩,⟨1,2,4617⟩,⟨1,3,2704⟩,⟨1,4,3721⟩,⟨2,3,2825⟩,⟨2,4,1808⟩,⟨3,4,6441⟩]⟩,
  ⟨103056,[⟨0,1,2825⟩,⟨0,2,2704⟩,⟨0,3,4617⟩,⟨0,5,912⟩,⟨1,2,912⟩,⟨1,3,16⟩,⟨1,5,3721⟩,⟨2,3,1808⟩,⟨2,5,1808⟩,⟨3,5,6441⟩]⟩,
  ⟨103056,[⟨0,1,1808⟩,⟨0,2,3721⟩,⟨0,4,4617⟩,⟨0,5,912⟩,⟨1,2,912⟩,⟨1,4,16⟩,⟨1,5,2704⟩,⟨2,4,1808⟩,⟨2,5,2825⟩,⟨4,5,6441⟩]⟩]

private theorem proof99 : SixCacheGram (decks 99) ∧ SixWeightCacheValid sixArchive99Rows (decks 99) := by decide +kernel

private def frame99 : CertifiedSixFrame (decks 99) := ⟨sixArchive99Rows,proof99.1,proof99.2⟩

private def sixArchive108Rows : Fin 6→SixWeightRow := ![
  ⟨361152,[⟨0,3,304⟩,⟨1,3,147⟩,⟨2,3,176⟩]⟩,
  ⟨361152,[⟨0,4,304⟩,⟨1,4,48⟩,⟨2,4,275⟩]⟩,
  ⟨361152,[⟨0,5,19⟩,⟨1,5,432⟩,⟨2,5,176⟩]⟩,
  ⟨90288,[⟨0,1,176⟩,⟨0,2,432⟩,⟨0,3,304⟩,⟨0,4,304⟩,⟨1,2,19⟩,⟨1,3,48⟩,⟨1,4,147⟩,⟨2,3,275⟩,⟨2,4,176⟩,⟨3,4,627⟩]⟩,
  ⟨90288,[⟨0,1,275⟩,⟨0,2,48⟩,⟨0,3,19⟩,⟨0,5,304⟩,⟨1,2,304⟩,⟨1,3,432⟩,⟨1,5,147⟩,⟨2,3,176⟩,⟨2,5,176⟩,⟨3,5,627⟩]⟩,
  ⟨90288,[⟨0,1,176⟩,⟨0,2,147⟩,⟨0,4,19⟩,⟨0,5,304⟩,⟨1,2,304⟩,⟨1,4,432⟩,⟨1,5,48⟩,⟨2,4,176⟩,⟨2,5,275⟩,⟨4,5,627⟩]⟩]

private theorem proof108 : SixCacheGram (decks 108) ∧ SixWeightCacheValid sixArchive108Rows (decks 108) := by decide +kernel

private def frame108 : CertifiedSixFrame (decks 108) := ⟨sixArchive108Rows,proof108.1,proof108.2⟩

private def sixArchive110Rows : Fin 6→SixWeightRow := ![
  ⟨149568,[⟨0,3,1425⟩,⟨1,3,256⟩,⟨2,3,656⟩]⟩,
  ⟨149568,[⟨0,4,912⟩,⟨1,4,400⟩,⟨2,4,1025⟩]⟩,
  ⟨6132288,[⟨1,5,41⟩,⟨2,5,16⟩]⟩,
  ⟨37392,[⟨0,1,656⟩,⟨0,2,1681⟩,⟨0,3,912⟩,⟨0,4,1425⟩,⟨1,3,400⟩,⟨1,4,256⟩,⟨2,3,1025⟩,⟨2,4,656⟩,⟨3,4,2337⟩]⟩,
  ⟨37392,[⟨0,1,1025⟩,⟨0,2,400⟩,⟨0,5,1425⟩,⟨1,2,912⟩,⟨1,3,1681⟩,⟨1,5,256⟩,⟨2,3,656⟩,⟨2,5,656⟩,⟨3,5,2337⟩]⟩,
  ⟨37392,[⟨0,1,656⟩,⟨0,2,256⟩,⟨0,5,912⟩,⟨1,2,1425⟩,⟨1,4,1681⟩,⟨1,5,400⟩,⟨2,4,656⟩,⟨2,5,1025⟩,⟨4,5,2337⟩]⟩]

private theorem proof110 : SixCacheGram (decks 110) ∧ SixWeightCacheValid sixArchive110Rows (decks 110) := by decide +kernel

private def frame110 : CertifiedSixFrame (decks 110) := ⟨sixArchive110Rows,proof110.1,proof110.2⟩

private def sixArchive112Rows : Fin 6→SixWeightRow := ![
  ⟨937536,[⟨0,3,2793⟩,⟨1,3,7744⟩,⟨2,3,4112⟩]⟩,
  ⟨937536,[⟨0,4,8208⟩,⟨1,4,16⟩,⟨2,4,6425⟩]⟩,
  ⟨937536,[⟨0,5,3648⟩,⟨1,5,6889⟩,⟨2,5,4112⟩]⟩,
  ⟨234384,[⟨0,1,4112⟩,⟨0,2,6889⟩,⟨0,3,8208⟩,⟨0,4,2793⟩,⟨1,2,3648⟩,⟨1,3,16⟩,⟨1,4,7744⟩,⟨2,3,6425⟩,⟨2,4,4112⟩,⟨3,4,14649⟩]⟩,
  ⟨234384,[⟨0,1,6425⟩,⟨0,2,16⟩,⟨0,3,3648⟩,⟨0,5,2793⟩,⟨1,2,8208⟩,⟨1,3,6889⟩,⟨1,5,7744⟩,⟨2,3,4112⟩,⟨2,5,4112⟩,⟨3,5,14649⟩]⟩,
  ⟨234384,[⟨0,1,4112⟩,⟨0,2,7744⟩,⟨0,4,3648⟩,⟨0,5,8208⟩,⟨1,2,2793⟩,⟨1,4,6889⟩,⟨1,5,16⟩,⟨2,4,4112⟩,⟨2,5,6425⟩,⟨4,5,14649⟩]⟩]

private theorem proof112 : SixCacheGram (decks 112) ∧ SixWeightCacheValid sixArchive112Rows (decks 112) := by decide +kernel

private def frame112 : CertifiedSixFrame (decks 112) := ⟨sixArchive112Rows,proof112.1,proof112.2⟩

private def sixArchive113Rows : Fin 6→SixWeightRow := ![
  ⟨445056,[⟨0,3,2793⟩,⟨1,3,2209⟩,⟨2,3,1952⟩]⟩,
  ⟨890112,[⟨0,4,1824⟩,⟨1,4,128⟩,⟨2,4,1525⟩]⟩,
  ⟨445056,[⟨0,5,513⟩,⟨1,5,4489⟩,⟨2,5,1952⟩]⟩,
  ⟨111264,[⟨0,1,1952⟩,⟨0,2,4489⟩,⟨0,3,3648⟩,⟨0,4,2793⟩,⟨1,2,513⟩,⟨1,3,256⟩,⟨1,4,2209⟩,⟨2,3,3050⟩,⟨2,4,1952⟩,⟨3,4,6954⟩]⟩,
  ⟨111264,[⟨0,1,3050⟩,⟨0,2,256⟩,⟨0,3,513⟩,⟨0,5,2793⟩,⟨1,2,3648⟩,⟨1,3,4489⟩,⟨1,5,2209⟩,⟨2,3,1952⟩,⟨2,5,1952⟩,⟨3,5,6954⟩]⟩,
  ⟨111264,[⟨0,1,1952⟩,⟨0,2,2209⟩,⟨0,4,513⟩,⟨0,5,3648⟩,⟨1,2,2793⟩,⟨1,4,4489⟩,⟨1,5,256⟩,⟨2,4,1952⟩,⟨2,5,3050⟩,⟨4,5,6954⟩]⟩]

private theorem proof113 : SixCacheGram (decks 113) ∧ SixWeightCacheValid sixArchive113Rows (decks 113) := by decide +kernel

private def frame113 : CertifiedSixFrame (decks 113) := ⟨sixArchive113Rows,proof113.1,proof113.2⟩

private def sixArchive114Rows : Fin 6→SixWeightRow := ![
  ⟨937536,[⟨0,3,3648⟩,⟨1,3,6889⟩,⟨2,3,4112⟩]⟩,
  ⟨937536,[⟨0,4,8208⟩,⟨1,4,16⟩,⟨2,4,6425⟩]⟩,
  ⟨937536,[⟨0,5,2793⟩,⟨1,5,7744⟩,⟨2,5,4112⟩]⟩,
  ⟨234384,[⟨0,1,4112⟩,⟨0,2,7744⟩,⟨0,3,8208⟩,⟨0,4,3648⟩,⟨1,2,2793⟩,⟨1,3,16⟩,⟨1,4,6889⟩,⟨2,3,6425⟩,⟨2,4,4112⟩,⟨3,4,14649⟩]⟩,
  ⟨234384,[⟨0,1,6425⟩,⟨0,2,16⟩,⟨0,3,2793⟩,⟨0,5,3648⟩,⟨1,2,8208⟩,⟨1,3,7744⟩,⟨1,5,6889⟩,⟨2,3,4112⟩,⟨2,5,4112⟩,⟨3,5,14649⟩]⟩,
  ⟨234384,[⟨0,1,4112⟩,⟨0,2,6889⟩,⟨0,4,2793⟩,⟨0,5,8208⟩,⟨1,2,3648⟩,⟨1,4,7744⟩,⟨1,5,16⟩,⟨2,4,4112⟩,⟨2,5,6425⟩,⟨4,5,14649⟩]⟩]

private theorem proof114 : SixCacheGram (decks 114) ∧ SixWeightCacheValid sixArchive114Rows (decks 114) := by decide +kernel

private def frame114 : CertifiedSixFrame (decks 114) := ⟨sixArchive114Rows,proof114.1,proof114.2⟩

private def sixArchive115Rows : Fin 6→SixWeightRow := ![
  ⟨412224,[⟨0,3,4617⟩,⟨1,3,16⟩,⟨2,3,1808⟩]⟩,
  ⟨412224,[⟨0,4,912⟩,⟨1,4,2704⟩,⟨2,4,2825⟩]⟩,
  ⟨412224,[⟨0,5,912⟩,⟨1,5,3721⟩,⟨2,5,1808⟩]⟩,
  ⟨103056,[⟨0,1,1808⟩,⟨0,2,3721⟩,⟨0,3,912⟩,⟨0,4,4617⟩,⟨1,2,912⟩,⟨1,3,2704⟩,⟨1,4,16⟩,⟨2,3,2825⟩,⟨2,4,1808⟩,⟨3,4,6441⟩]⟩,
  ⟨103056,[⟨0,1,2825⟩,⟨0,2,2704⟩,⟨0,3,912⟩,⟨0,5,4617⟩,⟨1,2,912⟩,⟨1,3,3721⟩,⟨1,5,16⟩,⟨2,3,1808⟩,⟨2,5,1808⟩,⟨3,5,6441⟩]⟩,
  ⟨103056,[⟨0,1,1808⟩,⟨0,2,16⟩,⟨0,4,912⟩,⟨0,5,912⟩,⟨1,2,4617⟩,⟨1,4,3721⟩,⟨1,5,2704⟩,⟨2,4,1808⟩,⟨2,5,2825⟩,⟨4,5,6441⟩]⟩]

private theorem proof115 : SixCacheGram (decks 115) ∧ SixWeightCacheValid sixArchive115Rows (decks 115) := by decide +kernel

private def frame115 : CertifiedSixFrame (decks 115) := ⟨sixArchive115Rows,proof115.1,proof115.2⟩

private def sixArchive117Rows : Fin 6→SixWeightRow := ![
  ⟨1156416,[⟨0,3,9633⟩,⟨1,3,3364⟩,⟨2,3,5072⟩]⟩,
  ⟨1156416,[⟨0,4,8208⟩,⟨1,4,1936⟩,⟨2,4,7925⟩]⟩,
  ⟨1156416,[⟨0,5,228⟩,⟨1,5,12769⟩,⟨2,5,5072⟩]⟩,
  ⟨289104,[⟨0,1,5072⟩,⟨0,2,12769⟩,⟨0,3,8208⟩,⟨0,4,9633⟩,⟨1,2,228⟩,⟨1,3,1936⟩,⟨1,4,3364⟩,⟨2,3,7925⟩,⟨2,4,5072⟩,⟨3,4,18069⟩]⟩,
  ⟨289104,[⟨0,1,7925⟩,⟨0,2,1936⟩,⟨0,3,228⟩,⟨0,5,9633⟩,⟨1,2,8208⟩,⟨1,3,12769⟩,⟨1,5,3364⟩,⟨2,3,5072⟩,⟨2,5,5072⟩,⟨3,5,18069⟩]⟩,
  ⟨289104,[⟨0,1,5072⟩,⟨0,2,3364⟩,⟨0,4,228⟩,⟨0,5,8208⟩,⟨1,2,9633⟩,⟨1,4,12769⟩,⟨1,5,1936⟩,⟨2,4,5072⟩,⟨2,5,7925⟩,⟨4,5,18069⟩]⟩]

private theorem proof117 : SixCacheGram (decks 117) ∧ SixWeightCacheValid sixArchive117Rows (decks 117) := by decide +kernel

private def frame117 : CertifiedSixFrame (decks 117) := ⟨sixArchive117Rows,proof117.1,proof117.2⟩

private def sixArchive118Rows : Fin 6→SixWeightRow := ![
  ⟨7846848,[⟨0,3,3724⟩,⟨1,3,6075⟩,⟨2,3,3824⟩]⟩,
  ⟨7846848,[⟨0,4,7600⟩,⟨1,4,48⟩,⟨2,4,5975⟩]⟩,
  ⟨7846848,[⟨0,5,2299⟩,⟨1,5,7500⟩,⟨2,5,3824⟩]⟩,
  ⟨1961712,[⟨0,1,3824⟩,⟨0,2,7500⟩,⟨0,3,7600⟩,⟨0,4,3724⟩,⟨1,2,2299⟩,⟨1,3,48⟩,⟨1,4,6075⟩,⟨2,3,5975⟩,⟨2,4,3824⟩,⟨3,4,13623⟩]⟩,
  ⟨1961712,[⟨0,1,5975⟩,⟨0,2,48⟩,⟨0,3,2299⟩,⟨0,5,3724⟩,⟨1,2,7600⟩,⟨1,3,7500⟩,⟨1,5,6075⟩,⟨2,3,3824⟩,⟨2,5,3824⟩,⟨3,5,13623⟩]⟩,
  ⟨1961712,[⟨0,1,3824⟩,⟨0,2,6075⟩,⟨0,4,2299⟩,⟨0,5,7600⟩,⟨1,2,3724⟩,⟨1,4,7500⟩,⟨1,5,48⟩,⟨2,4,3824⟩,⟨2,5,5975⟩,⟨4,5,13623⟩]⟩]

private theorem proof118 : SixCacheGram (decks 118) ∧ SixWeightCacheValid sixArchive118Rows (decks 118) := by decide +kernel

private def frame118 : CertifiedSixFrame (decks 118) := ⟨sixArchive118Rows,proof118.1,proof118.2⟩

private def sixArchive119Rows : Fin 6→SixWeightRow := ![
  ⟨1243968,[⟨0,3,11172⟩,⟨1,3,2809⟩,⟨2,3,5456⟩]⟩,
  ⟨1243968,[⟨0,4,8208⟩,⟨1,4,2704⟩,⟨2,4,8525⟩]⟩,
  ⟨1243968,[⟨0,5,57⟩,⟨1,5,13924⟩,⟨2,5,5456⟩]⟩,
  ⟨310992,[⟨0,1,5456⟩,⟨0,2,13924⟩,⟨0,3,8208⟩,⟨0,4,11172⟩,⟨1,2,57⟩,⟨1,3,2704⟩,⟨1,4,2809⟩,⟨2,3,8525⟩,⟨2,4,5456⟩,⟨3,4,19437⟩]⟩,
  ⟨310992,[⟨0,1,8525⟩,⟨0,2,2704⟩,⟨0,3,57⟩,⟨0,5,11172⟩,⟨1,2,8208⟩,⟨1,3,13924⟩,⟨1,5,2809⟩,⟨2,3,5456⟩,⟨2,5,5456⟩,⟨3,5,19437⟩]⟩,
  ⟨310992,[⟨0,1,5456⟩,⟨0,2,2809⟩,⟨0,4,57⟩,⟨0,5,8208⟩,⟨1,2,11172⟩,⟨1,4,13924⟩,⟨1,5,2704⟩,⟨2,4,5456⟩,⟨2,5,8525⟩,⟨4,5,19437⟩]⟩]

private theorem proof119 : SixCacheGram (decks 119) ∧ SixWeightCacheValid sixArchive119Rows (decks 119) := by decide +kernel

private def frame119 : CertifiedSixFrame (decks 119) := ⟨sixArchive119Rows,proof119.1,proof119.2⟩

private def sixArchive120Rows : Fin 6→SixWeightRow := ![
  ⟨1845888,[⟨0,3,12825⟩,⟨1,3,7921⟩,⟨2,3,8096⟩]⟩,
  ⟨3691776,[⟨0,4,7296⟩,⟨1,4,800⟩,⟨2,4,6325⟩]⟩,
  ⟨1845888,[⟨0,5,1425⟩,⟨1,5,19321⟩,⟨2,5,8096⟩]⟩,
  ⟨461472,[⟨0,1,8096⟩,⟨0,2,19321⟩,⟨0,3,14592⟩,⟨0,4,12825⟩,⟨1,2,1425⟩,⟨1,3,1600⟩,⟨1,4,7921⟩,⟨2,3,12650⟩,⟨2,4,8096⟩,⟨3,4,28842⟩]⟩,
  ⟨461472,[⟨0,1,12650⟩,⟨0,2,1600⟩,⟨0,3,1425⟩,⟨0,5,12825⟩,⟨1,2,14592⟩,⟨1,3,19321⟩,⟨1,5,7921⟩,⟨2,3,8096⟩,⟨2,5,8096⟩,⟨3,5,28842⟩]⟩,
  ⟨461472,[⟨0,1,8096⟩,⟨0,2,7921⟩,⟨0,4,1425⟩,⟨0,5,14592⟩,⟨1,2,12825⟩,⟨1,4,19321⟩,⟨1,5,1600⟩,⟨2,4,8096⟩,⟨2,5,12650⟩,⟨4,5,28842⟩]⟩]

private theorem proof120 : SixCacheGram (decks 120) ∧ SixWeightCacheValid sixArchive120Rows (decks 120) := by decide +kernel

private def frame120 : CertifiedSixFrame (decks 120) := ⟨sixArchive120Rows,proof120.1,proof120.2⟩

def certifiedSixPart01 (i : ℕ) : Option (CertifiedSixFrame (decks i)) :=
  (if i < 94 then (if i < 82 then (if i < 77 then (if i < 75 then (if i < 74 then (if eq : i=71 then some (eq.symm ▸ frame71) else none) else (if eq : i=74 then some (eq.symm ▸ frame74) else none)) else (if i < 76 then (if eq : i=75 then some (eq.symm ▸ frame75) else none) else (if eq : i=76 then some (eq.symm ▸ frame76) else none))) else (if i < 79 then (if i < 78 then (if eq : i=77 then some (eq.symm ▸ frame77) else none) else (if eq : i=78 then some (eq.symm ▸ frame78) else none)) else (if i < 80 then (if eq : i=79 then some (eq.symm ▸ frame79) else none) else (if eq : i=80 then some (eq.symm ▸ frame80) else none)))) else (if i < 89 then (if i < 86 then (if i < 84 then (if eq : i=82 then some (eq.symm ▸ frame82) else none) else (if eq : i=84 then some (eq.symm ▸ frame84) else none)) else (if i < 87 then (if eq : i=86 then some (eq.symm ▸ frame86) else none) else (if eq : i=87 then some (eq.symm ▸ frame87) else none))) else (if i < 92 then (if i < 90 then (if eq : i=89 then some (eq.symm ▸ frame89) else none) else (if eq : i=90 then some (eq.symm ▸ frame90) else none)) else (if i < 93 then (if eq : i=92 then some (eq.symm ▸ frame92) else none) else (if eq : i=93 then some (eq.symm ▸ frame93) else none))))) else (if i < 112 then (if i < 98 then (if i < 96 then (if i < 95 then (if eq : i=94 then some (eq.symm ▸ frame94) else none) else (if eq : i=95 then some (eq.symm ▸ frame95) else none)) else (if i < 97 then (if eq : i=96 then some (eq.symm ▸ frame96) else none) else (if eq : i=97 then some (eq.symm ▸ frame97) else none))) else (if i < 108 then (if i < 99 then (if eq : i=98 then some (eq.symm ▸ frame98) else none) else (if eq : i=99 then some (eq.symm ▸ frame99) else none)) else (if i < 110 then (if eq : i=108 then some (eq.symm ▸ frame108) else none) else (if eq : i=110 then some (eq.symm ▸ frame110) else none)))) else (if i < 117 then (if i < 114 then (if i < 113 then (if eq : i=112 then some (eq.symm ▸ frame112) else none) else (if eq : i=113 then some (eq.symm ▸ frame113) else none)) else (if i < 115 then (if eq : i=114 then some (eq.symm ▸ frame114) else none) else (if eq : i=115 then some (eq.symm ▸ frame115) else none))) else (if i < 119 then (if i < 118 then (if eq : i=117 then some (eq.symm ▸ frame117) else none) else (if eq : i=118 then some (eq.symm ▸ frame118) else none)) else (if i < 120 then (if eq : i=119 then some (eq.symm ▸ frame119) else none) else (if eq : i=120 then some (eq.symm ▸ frame120) else none))))))

end VolumePaper.PairEnd.SixExplicitCore.Data
