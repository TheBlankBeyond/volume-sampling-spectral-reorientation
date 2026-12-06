import VolumePaper.PairEndSixCachedTree
import VolumePaper.PairEndSixCoverDeck
import VolumePaper.PairEndSixCachedFrame51

namespace VolumePaper.PairEnd.SixExplicitCore.Data
open Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def sixArchive0Rows : Fin 6→SixWeightRow := ![
  ⟨131328,[⟨0,3,32⟩,⟨1,3,6⟩,⟨2,3,19⟩]⟩,
  ⟨65664,[⟨0,4,1⟩,⟨1,4,75⟩,⟨2,4,38⟩]⟩,
  ⟨65664,[⟨0,5,49⟩,⟨1,5,27⟩,⟨2,5,38⟩]⟩,
  ⟨16416,[⟨0,1,38⟩,⟨0,2,27⟩,⟨0,3,1⟩,⟨0,4,64⟩,⟨1,2,49⟩,⟨1,3,75⟩,⟨1,4,12⟩,⟨2,3,38⟩,⟨2,4,38⟩,⟨3,4,114⟩]⟩,
  ⟨16416,[⟨0,1,38⟩,⟨0,2,75⟩,⟨0,3,49⟩,⟨0,5,64⟩,⟨1,2,1⟩,⟨1,3,27⟩,⟨1,5,12⟩,⟨2,3,38⟩,⟨2,5,38⟩,⟨3,5,114⟩]⟩,
  ⟨16416,[⟨0,1,38⟩,⟨0,2,12⟩,⟨0,4,49⟩,⟨0,5,1⟩,⟨1,2,64⟩,⟨1,4,27⟩,⟨1,5,75⟩,⟨2,4,38⟩,⟨2,5,38⟩,⟨4,5,114⟩]⟩]

private theorem proof0 : SixCacheGram (decks 0) ∧ SixWeightCacheValid sixArchive0Rows (decks 0) := by decide +kernel

private def frame0 : CertifiedSixFrame (decks 0) := ⟨sixArchive0Rows,proof0.1,proof0.2⟩

private def sixArchive2Rows : Fin 6→SixWeightRow := ![
  ⟨44928,[⟨0,3,49⟩,⟨1,3,3⟩,⟨2,3,26⟩]⟩,
  ⟨89856,[⟨0,4,2⟩,⟨1,4,24⟩,⟨2,4,13⟩]⟩,
  ⟨44928,[⟨0,5,25⟩,⟨1,5,27⟩,⟨2,5,26⟩]⟩,
  ⟨11232,[⟨0,1,26⟩,⟨0,2,27⟩,⟨0,3,4⟩,⟨0,4,49⟩,⟨1,2,25⟩,⟨1,3,48⟩,⟨1,4,3⟩,⟨2,3,26⟩,⟨2,4,26⟩,⟨3,4,78⟩]⟩,
  ⟨11232,[⟨0,1,26⟩,⟨0,2,48⟩,⟨0,3,25⟩,⟨0,5,49⟩,⟨1,2,4⟩,⟨1,3,27⟩,⟨1,5,3⟩,⟨2,3,26⟩,⟨2,5,26⟩,⟨3,5,78⟩]⟩,
  ⟨11232,[⟨0,1,26⟩,⟨0,2,3⟩,⟨0,4,25⟩,⟨0,5,4⟩,⟨1,2,49⟩,⟨1,4,27⟩,⟨1,5,48⟩,⟨2,4,26⟩,⟨2,5,26⟩,⟨4,5,78⟩]⟩]

private theorem proof2 : SixCacheGram (decks 2) ∧ SixWeightCacheValid sixArchive2Rows (decks 2) := by decide +kernel

private def frame2 : CertifiedSixFrame (decks 2) := ⟨sixArchive2Rows,proof2.1,proof2.2⟩

private def sixArchive6Rows : Fin 6→SixWeightRow := ![
  ⟨7296,[⟨0,3,27⟩,⟨1,3,49⟩,⟨2,3,38⟩]⟩,
  ⟨14592,[⟨0,4,6⟩,⟨1,4,32⟩,⟨2,4,19⟩]⟩,
  ⟨7296,[⟨0,5,75⟩,⟨1,5,1⟩,⟨2,5,38⟩]⟩,
  ⟨1824,[⟨0,1,38⟩,⟨0,2,1⟩,⟨0,3,12⟩,⟨0,4,27⟩,⟨1,2,75⟩,⟨1,3,64⟩,⟨1,4,49⟩,⟨2,3,38⟩,⟨2,4,38⟩,⟨3,4,114⟩]⟩,
  ⟨1824,[⟨0,1,38⟩,⟨0,2,64⟩,⟨0,3,75⟩,⟨0,5,27⟩,⟨1,2,12⟩,⟨1,3,1⟩,⟨1,5,49⟩,⟨2,3,38⟩,⟨2,5,38⟩,⟨3,5,114⟩]⟩,
  ⟨1824,[⟨0,1,38⟩,⟨0,2,49⟩,⟨0,4,75⟩,⟨0,5,12⟩,⟨1,2,27⟩,⟨1,4,1⟩,⟨1,5,64⟩,⟨2,4,38⟩,⟨2,5,38⟩,⟨4,5,114⟩]⟩]

private theorem proof6 : SixCacheGram (decks 6) ∧ SixWeightCacheValid sixArchive6Rows (decks 6) := by decide +kernel

private def frame6 : CertifiedSixFrame (decks 6) := ⟨sixArchive6Rows,proof6.1,proof6.2⟩

private def sixArchive9Rows : Fin 6→SixWeightRow := ![
  ⟨4992,[⟨0,3,27⟩,⟨1,3,25⟩,⟨2,3,26⟩]⟩,
  ⟨9984,[⟨0,4,24⟩,⟨1,4,2⟩,⟨2,4,13⟩]⟩,
  ⟨4992,[⟨0,5,3⟩,⟨1,5,49⟩,⟨2,5,26⟩]⟩,
  ⟨1248,[⟨0,1,26⟩,⟨0,2,49⟩,⟨0,3,48⟩,⟨0,4,27⟩,⟨1,2,3⟩,⟨1,3,4⟩,⟨1,4,25⟩,⟨2,3,26⟩,⟨2,4,26⟩,⟨3,4,78⟩]⟩,
  ⟨1248,[⟨0,1,26⟩,⟨0,2,4⟩,⟨0,3,3⟩,⟨0,5,27⟩,⟨1,2,48⟩,⟨1,3,49⟩,⟨1,5,25⟩,⟨2,3,26⟩,⟨2,5,26⟩,⟨3,5,78⟩]⟩,
  ⟨1248,[⟨0,1,26⟩,⟨0,2,25⟩,⟨0,4,3⟩,⟨0,5,48⟩,⟨1,2,27⟩,⟨1,4,49⟩,⟨1,5,4⟩,⟨2,4,26⟩,⟨2,5,26⟩,⟨4,5,78⟩]⟩]

private theorem proof9 : SixCacheGram (decks 9) ∧ SixWeightCacheValid sixArchive9Rows (decks 9) := by decide +kernel

private def frame9 : CertifiedSixFrame (decks 9) := ⟨sixArchive9Rows,proof9.1,proof9.2⟩

private def sixArchive10Rows : Fin 6→SixWeightRow := ![
  ⟨7296,[⟨0,3,27⟩,⟨1,3,49⟩,⟨2,3,38⟩]⟩,
  ⟨7296,[⟨0,4,75⟩,⟨1,4,1⟩,⟨2,4,38⟩]⟩,
  ⟨14592,[⟨0,5,6⟩,⟨1,5,32⟩,⟨2,5,19⟩]⟩,
  ⟨1824,[⟨0,1,38⟩,⟨0,2,64⟩,⟨0,3,75⟩,⟨0,4,27⟩,⟨1,2,12⟩,⟨1,3,1⟩,⟨1,4,49⟩,⟨2,3,38⟩,⟨2,4,38⟩,⟨3,4,114⟩]⟩,
  ⟨1824,[⟨0,1,38⟩,⟨0,2,1⟩,⟨0,3,12⟩,⟨0,5,27⟩,⟨1,2,75⟩,⟨1,3,64⟩,⟨1,5,49⟩,⟨2,3,38⟩,⟨2,5,38⟩,⟨3,5,114⟩]⟩,
  ⟨1824,[⟨0,1,38⟩,⟨0,2,49⟩,⟨0,4,12⟩,⟨0,5,75⟩,⟨1,2,27⟩,⟨1,4,64⟩,⟨1,5,1⟩,⟨2,4,38⟩,⟨2,5,38⟩,⟨4,5,114⟩]⟩]

private theorem proof10 : SixCacheGram (decks 10) ∧ SixWeightCacheValid sixArchive10Rows (decks 10) := by decide +kernel

private def frame10 : CertifiedSixFrame (decks 10) := ⟨sixArchive10Rows,proof10.1,proof10.2⟩

private def sixArchive13Rows : Fin 6→SixWeightRow := ![
  ⟨6912,[⟨0,3,2⟩,⟨2,3,1⟩]⟩,
  ⟨3456,[⟨0,4,1⟩,⟨1,4,3⟩,⟨2,4,2⟩]⟩,
  ⟨3456,[⟨0,5,1⟩,⟨1,5,3⟩,⟨2,5,2⟩]⟩,
  ⟨864,[⟨0,1,2⟩,⟨0,2,3⟩,⟨0,3,1⟩,⟨0,4,4⟩,⟨1,2,1⟩,⟨1,3,3⟩,⟨2,3,2⟩,⟨2,4,2⟩,⟨3,4,6⟩]⟩,
  ⟨864,[⟨0,1,2⟩,⟨0,2,3⟩,⟨0,3,1⟩,⟨0,5,4⟩,⟨1,2,1⟩,⟨1,3,3⟩,⟨2,3,2⟩,⟨2,5,2⟩,⟨3,5,6⟩]⟩,
  ⟨864,[⟨0,1,2⟩,⟨0,4,1⟩,⟨0,5,1⟩,⟨1,2,4⟩,⟨1,4,3⟩,⟨1,5,3⟩,⟨2,4,2⟩,⟨2,5,2⟩,⟨4,5,6⟩]⟩]

private theorem proof13 : SixCacheGram (decks 13) ∧ SixWeightCacheValid sixArchive13Rows (decks 13) := by decide +kernel

private def frame13 : CertifiedSixFrame (decks 13) := ⟨sixArchive13Rows,proof13.1,proof13.2⟩

private def sixArchive14Rows : Fin 6→SixWeightRow := ![
  ⟨5376,[⟨0,3,6⟩,⟨1,3,8⟩,⟨2,3,7⟩]⟩,
  ⟨2688,[⟨0,4,27⟩,⟨1,4,1⟩,⟨2,4,14⟩]⟩,
  ⟨2688,[⟨0,5,3⟩,⟨1,5,25⟩,⟨2,5,14⟩]⟩,
  ⟨672,[⟨0,1,14⟩,⟨0,2,25⟩,⟨0,3,27⟩,⟨0,4,12⟩,⟨1,2,3⟩,⟨1,3,1⟩,⟨1,4,16⟩,⟨2,3,14⟩,⟨2,4,14⟩,⟨3,4,42⟩]⟩,
  ⟨672,[⟨0,1,14⟩,⟨0,2,1⟩,⟨0,3,3⟩,⟨0,5,12⟩,⟨1,2,27⟩,⟨1,3,25⟩,⟨1,5,16⟩,⟨2,3,14⟩,⟨2,5,14⟩,⟨3,5,42⟩]⟩,
  ⟨672,[⟨0,1,14⟩,⟨0,2,16⟩,⟨0,4,3⟩,⟨0,5,27⟩,⟨1,2,12⟩,⟨1,4,25⟩,⟨1,5,1⟩,⟨2,4,14⟩,⟨2,5,14⟩,⟨4,5,42⟩]⟩]

private theorem proof14 : SixCacheGram (decks 14) ∧ SixWeightCacheValid sixArchive14Rows (decks 14) := by decide +kernel

private def frame14 : CertifiedSixFrame (decks 14) := ⟨sixArchive14Rows,proof14.1,proof14.2⟩

private def sixArchive21Rows : Fin 6→SixWeightRow := ![
  ⟨384,[⟨0,3,3⟩,⟨1,3,1⟩,⟨2,3,2⟩]⟩,
  ⟨384,[⟨0,4,3⟩,⟨1,4,1⟩,⟨2,4,2⟩]⟩,
  ⟨768,[⟨1,5,2⟩,⟨2,5,1⟩]⟩,
  ⟨96,[⟨0,1,2⟩,⟨0,2,4⟩,⟨0,3,3⟩,⟨0,4,3⟩,⟨1,3,1⟩,⟨1,4,1⟩,⟨2,3,2⟩,⟨2,4,2⟩,⟨3,4,6⟩]⟩,
  ⟨96,[⟨0,1,2⟩,⟨0,2,1⟩,⟨0,5,3⟩,⟨1,2,3⟩,⟨1,3,4⟩,⟨1,5,1⟩,⟨2,3,2⟩,⟨2,5,2⟩,⟨3,5,6⟩]⟩,
  ⟨96,[⟨0,1,2⟩,⟨0,2,1⟩,⟨0,5,3⟩,⟨1,2,3⟩,⟨1,4,4⟩,⟨1,5,1⟩,⟨2,4,2⟩,⟨2,5,2⟩,⟨4,5,6⟩]⟩]

private theorem proof21 : SixCacheGram (decks 21) ∧ SixWeightCacheValid sixArchive21Rows (decks 21) := by decide +kernel

private def frame21 : CertifiedSixFrame (decks 21) := ⟨sixArchive21Rows,proof21.1,proof21.2⟩

private def sixArchive39Rows : Fin 6→SixWeightRow := ![
  ⟨2688,[⟨0,3,27⟩,⟨1,3,1⟩,⟨2,3,14⟩]⟩,
  ⟨5376,[⟨0,4,6⟩,⟨1,4,8⟩,⟨2,4,7⟩]⟩,
  ⟨2688,[⟨0,5,3⟩,⟨1,5,25⟩,⟨2,5,14⟩]⟩,
  ⟨672,[⟨0,1,14⟩,⟨0,2,25⟩,⟨0,3,12⟩,⟨0,4,27⟩,⟨1,2,3⟩,⟨1,3,16⟩,⟨1,4,1⟩,⟨2,3,14⟩,⟨2,4,14⟩,⟨3,4,42⟩]⟩,
  ⟨672,[⟨0,1,14⟩,⟨0,2,16⟩,⟨0,3,3⟩,⟨0,5,27⟩,⟨1,2,12⟩,⟨1,3,25⟩,⟨1,5,1⟩,⟨2,3,14⟩,⟨2,5,14⟩,⟨3,5,42⟩]⟩,
  ⟨672,[⟨0,1,14⟩,⟨0,2,1⟩,⟨0,4,3⟩,⟨0,5,12⟩,⟨1,2,27⟩,⟨1,4,25⟩,⟨1,5,16⟩,⟨2,4,14⟩,⟨2,5,14⟩,⟨4,5,42⟩]⟩]

private theorem proof39 : SixCacheGram (decks 39) ∧ SixWeightCacheValid sixArchive39Rows (decks 39) := by decide +kernel

private def frame39 : CertifiedSixFrame (decks 39) := ⟨sixArchive39Rows,proof39.1,proof39.2⟩

private def sixArchive41Rows : Fin 6→SixWeightRow := ![
  ⟨48384,[⟨0,3,8⟩,⟨1,3,6⟩,⟨2,3,7⟩]⟩,
  ⟨24192,[⟨0,4,25⟩,⟨1,4,3⟩,⟨2,4,14⟩]⟩,
  ⟨24192,[⟨0,5,1⟩,⟨1,5,27⟩,⟨2,5,14⟩]⟩,
  ⟨6048,[⟨0,1,14⟩,⟨0,2,27⟩,⟨0,3,25⟩,⟨0,4,16⟩,⟨1,2,1⟩,⟨1,3,3⟩,⟨1,4,12⟩,⟨2,3,14⟩,⟨2,4,14⟩,⟨3,4,42⟩]⟩,
  ⟨6048,[⟨0,1,14⟩,⟨0,2,3⟩,⟨0,3,1⟩,⟨0,5,16⟩,⟨1,2,25⟩,⟨1,3,27⟩,⟨1,5,12⟩,⟨2,3,14⟩,⟨2,5,14⟩,⟨3,5,42⟩]⟩,
  ⟨6048,[⟨0,1,14⟩,⟨0,2,12⟩,⟨0,4,1⟩,⟨0,5,25⟩,⟨1,2,16⟩,⟨1,4,27⟩,⟨1,5,3⟩,⟨2,4,14⟩,⟨2,5,14⟩,⟨4,5,42⟩]⟩]

private theorem proof41 : SixCacheGram (decks 41) ∧ SixWeightCacheValid sixArchive41Rows (decks 41) := by decide +kernel

private def frame41 : CertifiedSixFrame (decks 41) := ⟨sixArchive41Rows,proof41.1,proof41.2⟩

private def sixArchive42Rows : Fin 6→SixWeightRow := ![
  ⟨9984,[⟨0,3,24⟩,⟨1,3,2⟩,⟨2,3,13⟩]⟩,
  ⟨4992,[⟨0,4,27⟩,⟨1,4,25⟩,⟨2,4,26⟩]⟩,
  ⟨4992,[⟨0,5,3⟩,⟨1,5,49⟩,⟨2,5,26⟩]⟩,
  ⟨1248,[⟨0,1,26⟩,⟨0,2,49⟩,⟨0,3,27⟩,⟨0,4,48⟩,⟨1,2,3⟩,⟨1,3,25⟩,⟨1,4,4⟩,⟨2,3,26⟩,⟨2,4,26⟩,⟨3,4,78⟩]⟩,
  ⟨1248,[⟨0,1,26⟩,⟨0,2,25⟩,⟨0,3,3⟩,⟨0,5,48⟩,⟨1,2,27⟩,⟨1,3,49⟩,⟨1,5,4⟩,⟨2,3,26⟩,⟨2,5,26⟩,⟨3,5,78⟩]⟩,
  ⟨1248,[⟨0,1,26⟩,⟨0,2,4⟩,⟨0,4,3⟩,⟨0,5,27⟩,⟨1,2,48⟩,⟨1,4,49⟩,⟨1,5,25⟩,⟨2,4,26⟩,⟨2,5,26⟩,⟨4,5,78⟩]⟩]

private theorem proof42 : SixCacheGram (decks 42) ∧ SixWeightCacheValid sixArchive42Rows (decks 42) := by decide +kernel

private def frame42 : CertifiedSixFrame (decks 42) := ⟨sixArchive42Rows,proof42.1,proof42.2⟩

private def sixArchive44Rows : Fin 6→SixWeightRow := ![
  ⟨44928,[⟨0,3,25⟩,⟨1,3,27⟩,⟨2,3,26⟩]⟩,
  ⟨44928,[⟨0,4,49⟩,⟨1,4,3⟩,⟨2,4,26⟩]⟩,
  ⟨89856,[⟨0,5,2⟩,⟨1,5,24⟩,⟨2,5,13⟩]⟩,
  ⟨11232,[⟨0,1,26⟩,⟨0,2,48⟩,⟨0,3,49⟩,⟨0,4,25⟩,⟨1,2,4⟩,⟨1,3,3⟩,⟨1,4,27⟩,⟨2,3,26⟩,⟨2,4,26⟩,⟨3,4,78⟩]⟩,
  ⟨11232,[⟨0,1,26⟩,⟨0,2,3⟩,⟨0,3,4⟩,⟨0,5,25⟩,⟨1,2,49⟩,⟨1,3,48⟩,⟨1,5,27⟩,⟨2,3,26⟩,⟨2,5,26⟩,⟨3,5,78⟩]⟩,
  ⟨11232,[⟨0,1,26⟩,⟨0,2,27⟩,⟨0,4,4⟩,⟨0,5,49⟩,⟨1,2,25⟩,⟨1,4,48⟩,⟨1,5,3⟩,⟨2,4,26⟩,⟨2,5,26⟩,⟨4,5,78⟩]⟩]

private theorem proof44 : SixCacheGram (decks 44) ∧ SixWeightCacheValid sixArchive44Rows (decks 44) := by decide +kernel

private def frame44 : CertifiedSixFrame (decks 44) := ⟨sixArchive44Rows,proof44.1,proof44.2⟩

private def sixArchive45Rows : Fin 6→SixWeightRow := ![
  ⟨24192,[⟨0,3,25⟩,⟨1,3,3⟩,⟨2,3,14⟩]⟩,
  ⟨48384,[⟨0,4,8⟩,⟨1,4,6⟩,⟨2,4,7⟩]⟩,
  ⟨24192,[⟨0,5,1⟩,⟨1,5,27⟩,⟨2,5,14⟩]⟩,
  ⟨6048,[⟨0,1,14⟩,⟨0,2,27⟩,⟨0,3,16⟩,⟨0,4,25⟩,⟨1,2,1⟩,⟨1,3,12⟩,⟨1,4,3⟩,⟨2,3,14⟩,⟨2,4,14⟩,⟨3,4,42⟩]⟩,
  ⟨6048,[⟨0,1,14⟩,⟨0,2,12⟩,⟨0,3,1⟩,⟨0,5,25⟩,⟨1,2,16⟩,⟨1,3,27⟩,⟨1,5,3⟩,⟨2,3,14⟩,⟨2,5,14⟩,⟨3,5,42⟩]⟩,
  ⟨6048,[⟨0,1,14⟩,⟨0,2,3⟩,⟨0,4,1⟩,⟨0,5,16⟩,⟨1,2,25⟩,⟨1,4,27⟩,⟨1,5,12⟩,⟨2,4,14⟩,⟨2,5,14⟩,⟨4,5,42⟩]⟩]

private theorem proof45 : SixCacheGram (decks 45) ∧ SixWeightCacheValid sixArchive45Rows (decks 45) := by decide +kernel

private def frame45 : CertifiedSixFrame (decks 45) := ⟨sixArchive45Rows,proof45.1,proof45.2⟩

private def sixArchive46Rows : Fin 6→SixWeightRow := ![
  ⟨7296,[⟨0,3,75⟩,⟨1,3,1⟩,⟨2,3,38⟩]⟩,
  ⟨7296,[⟨0,4,27⟩,⟨1,4,49⟩,⟨2,4,38⟩]⟩,
  ⟨14592,[⟨0,5,6⟩,⟨1,5,32⟩,⟨2,5,19⟩]⟩,
  ⟨1824,[⟨0,1,38⟩,⟨0,2,64⟩,⟨0,3,27⟩,⟨0,4,75⟩,⟨1,2,12⟩,⟨1,3,49⟩,⟨1,4,1⟩,⟨2,3,38⟩,⟨2,4,38⟩,⟨3,4,114⟩]⟩,
  ⟨1824,[⟨0,1,38⟩,⟨0,2,49⟩,⟨0,3,12⟩,⟨0,5,75⟩,⟨1,2,27⟩,⟨1,3,64⟩,⟨1,5,1⟩,⟨2,3,38⟩,⟨2,5,38⟩,⟨3,5,114⟩]⟩,
  ⟨1824,[⟨0,1,38⟩,⟨0,2,1⟩,⟨0,4,12⟩,⟨0,5,27⟩,⟨1,2,75⟩,⟨1,4,64⟩,⟨1,5,49⟩,⟨2,4,38⟩,⟨2,5,38⟩,⟨4,5,114⟩]⟩]

private theorem proof46 : SixCacheGram (decks 46) ∧ SixWeightCacheValid sixArchive46Rows (decks 46) := by decide +kernel

private def frame46 : CertifiedSixFrame (decks 46) := ⟨sixArchive46Rows,proof46.1,proof46.2⟩

private def sixArchive48Rows : Fin 6→SixWeightRow := ![
  ⟨65664,[⟨0,3,49⟩,⟨1,3,27⟩,⟨2,3,38⟩]⟩,
  ⟨131328,[⟨0,4,32⟩,⟨1,4,6⟩,⟨2,4,19⟩]⟩,
  ⟨65664,[⟨0,5,1⟩,⟨1,5,75⟩,⟨2,5,38⟩]⟩,
  ⟨16416,[⟨0,1,38⟩,⟨0,2,75⟩,⟨0,3,64⟩,⟨0,4,49⟩,⟨1,2,1⟩,⟨1,3,12⟩,⟨1,4,27⟩,⟨2,3,38⟩,⟨2,4,38⟩,⟨3,4,114⟩]⟩,
  ⟨16416,[⟨0,1,38⟩,⟨0,2,12⟩,⟨0,3,1⟩,⟨0,5,49⟩,⟨1,2,64⟩,⟨1,3,75⟩,⟨1,5,27⟩,⟨2,3,38⟩,⟨2,5,38⟩,⟨3,5,114⟩]⟩,
  ⟨16416,[⟨0,1,38⟩,⟨0,2,27⟩,⟨0,4,1⟩,⟨0,5,64⟩,⟨1,2,49⟩,⟨1,4,75⟩,⟨1,5,12⟩,⟨2,4,38⟩,⟨2,5,38⟩,⟨4,5,114⟩]⟩]

private theorem proof48 : SixCacheGram (decks 48) ∧ SixWeightCacheValid sixArchive48Rows (decks 48) := by decide +kernel

private def frame48 : CertifiedSixFrame (decks 48) := ⟨sixArchive48Rows,proof48.1,proof48.2⟩

private def sixArchive49Rows : Fin 6→SixWeightRow := ![
  ⟨44928,[⟨0,3,49⟩,⟨1,3,3⟩,⟨2,3,26⟩]⟩,
  ⟨44928,[⟨0,4,25⟩,⟨1,4,27⟩,⟨2,4,26⟩]⟩,
  ⟨89856,[⟨0,5,2⟩,⟨1,5,24⟩,⟨2,5,13⟩]⟩,
  ⟨11232,[⟨0,1,26⟩,⟨0,2,48⟩,⟨0,3,25⟩,⟨0,4,49⟩,⟨1,2,4⟩,⟨1,3,27⟩,⟨1,4,3⟩,⟨2,3,26⟩,⟨2,4,26⟩,⟨3,4,78⟩]⟩,
  ⟨11232,[⟨0,1,26⟩,⟨0,2,27⟩,⟨0,3,4⟩,⟨0,5,49⟩,⟨1,2,25⟩,⟨1,3,48⟩,⟨1,5,3⟩,⟨2,3,26⟩,⟨2,5,26⟩,⟨3,5,78⟩]⟩,
  ⟨11232,[⟨0,1,26⟩,⟨0,2,3⟩,⟨0,4,4⟩,⟨0,5,25⟩,⟨1,2,49⟩,⟨1,4,48⟩,⟨1,5,27⟩,⟨2,4,26⟩,⟨2,5,26⟩,⟨4,5,78⟩]⟩]

private theorem proof49 : SixCacheGram (decks 49) ∧ SixWeightCacheValid sixArchive49Rows (decks 49) := by decide +kernel

private def frame49 : CertifiedSixFrame (decks 49) := ⟨sixArchive49Rows,proof49.1,proof49.2⟩

private def sixArchive50Rows : Fin 6→SixWeightRow := ![
  ⟨131328,[⟨0,3,32⟩,⟨1,3,6⟩,⟨2,3,19⟩]⟩,
  ⟨65664,[⟨0,4,49⟩,⟨1,4,27⟩,⟨2,4,38⟩]⟩,
  ⟨65664,[⟨0,5,1⟩,⟨1,5,75⟩,⟨2,5,38⟩]⟩,
  ⟨16416,[⟨0,1,38⟩,⟨0,2,75⟩,⟨0,3,49⟩,⟨0,4,64⟩,⟨1,2,1⟩,⟨1,3,27⟩,⟨1,4,12⟩,⟨2,3,38⟩,⟨2,4,38⟩,⟨3,4,114⟩]⟩,
  ⟨16416,[⟨0,1,38⟩,⟨0,2,27⟩,⟨0,3,1⟩,⟨0,5,64⟩,⟨1,2,49⟩,⟨1,3,75⟩,⟨1,5,12⟩,⟨2,3,38⟩,⟨2,5,38⟩,⟨3,5,114⟩]⟩,
  ⟨16416,[⟨0,1,38⟩,⟨0,2,12⟩,⟨0,4,1⟩,⟨0,5,49⟩,⟨1,2,64⟩,⟨1,4,75⟩,⟨1,5,27⟩,⟨2,4,38⟩,⟨2,5,38⟩,⟨4,5,114⟩]⟩]

private theorem proof50 : SixCacheGram (decks 50) ∧ SixWeightCacheValid sixArchive50Rows (decks 50) := by decide +kernel

private def frame50 : CertifiedSixFrame (decks 50) := ⟨sixArchive50Rows,proof50.1,proof50.2⟩

private theorem gram51 : SixCacheGram (decks 51) := by decide +kernel

private def frame51 : CertifiedSixFrame (decks 51) := ⟨sixArchive51Rows,gram51,sixArchive51_valid⟩

private def sixArchive52Rows : Fin 6→SixWeightRow := ![
  ⟨9161868096,[⟨0,3,28900⟩,⟨1,3,2793⟩,⟨2,3,12368⟩]⟩,
  ⟨9161868096,[⟨0,4,13225⟩,⟨1,4,18468⟩,⟨2,4,12368⟩]⟩,
  ⟨9161868096,[⟨0,5,1936⟩,⟨1,5,22800⟩,⟨2,5,19325⟩]⟩,
  ⟨2290467024,[⟨0,1,19325⟩,⟨0,2,22800⟩,⟨0,3,13225⟩,⟨0,4,28900⟩,⟨1,2,1936⟩,⟨1,3,18468⟩,⟨1,4,2793⟩,⟨2,3,12368⟩,⟨2,4,12368⟩,⟨3,4,44061⟩]⟩,
  ⟨2290467024,[⟨0,1,12368⟩,⟨0,2,18468⟩,⟨0,3,1936⟩,⟨0,5,28900⟩,⟨1,2,13225⟩,⟨1,3,22800⟩,⟨1,5,2793⟩,⟨2,3,19325⟩,⟨2,5,12368⟩,⟨3,5,44061⟩]⟩,
  ⟨2290467024,[⟨0,1,12368⟩,⟨0,2,2793⟩,⟨0,4,1936⟩,⟨0,5,13225⟩,⟨1,2,28900⟩,⟨1,4,22800⟩,⟨1,5,18468⟩,⟨2,4,19325⟩,⟨2,5,12368⟩,⟨4,5,44061⟩]⟩]

private theorem proof52 : SixCacheGram (decks 52) ∧ SixWeightCacheValid sixArchive52Rows (decks 52) := by decide +kernel

private def frame52 : CertifiedSixFrame (decks 52) := ⟨sixArchive52Rows,proof52.1,proof52.2⟩

private def sixArchive53Rows : Fin 6→SixWeightRow := ![
  ⟨25494409152,[⟨0,3,7500⟩,⟨1,3,2299⟩,⟨2,3,3824⟩]⟩,
  ⟨25494409152,[⟨0,4,6075⟩,⟨1,4,3724⟩,⟨2,4,3824⟩]⟩,
  ⟨25494409152,[⟨0,5,48⟩,⟨1,5,7600⟩,⟨2,5,5975⟩]⟩,
  ⟨6373602288,[⟨0,1,5975⟩,⟨0,2,7600⟩,⟨0,3,6075⟩,⟨0,4,7500⟩,⟨1,2,48⟩,⟨1,3,3724⟩,⟨1,4,2299⟩,⟨2,3,3824⟩,⟨2,4,3824⟩,⟨3,4,13623⟩]⟩,
  ⟨6373602288,[⟨0,1,3824⟩,⟨0,2,3724⟩,⟨0,3,48⟩,⟨0,5,7500⟩,⟨1,2,6075⟩,⟨1,3,7600⟩,⟨1,5,2299⟩,⟨2,3,5975⟩,⟨2,5,3824⟩,⟨3,5,13623⟩]⟩,
  ⟨6373602288,[⟨0,1,3824⟩,⟨0,2,2299⟩,⟨0,4,48⟩,⟨0,5,6075⟩,⟨1,2,7500⟩,⟨1,4,7600⟩,⟨1,5,3724⟩,⟨2,4,5975⟩,⟨2,5,3824⟩,⟨4,5,13623⟩]⟩]

private theorem proof53 : SixCacheGram (decks 53) ∧ SixWeightCacheValid sixArchive53Rows (decks 53) := by decide +kernel

private def frame53 : CertifiedSixFrame (decks 53) := ⟨sixArchive53Rows,proof53.1,proof53.2⟩

private def sixArchive54Rows : Fin 6→SixWeightRow := ![
  ⟨6566203008,[⟨0,3,22201⟩,⟨1,3,513⟩,⟨2,3,8864⟩]⟩,
  ⟨6566203008,[⟨0,4,6241⟩,⟨1,4,16473⟩,⟨2,4,8864⟩]⟩,
  ⟨13132406016,[⟨0,5,1568⟩,⟨1,5,7296⟩,⟨2,5,6925⟩]⟩,
  ⟨1641550752,[⟨0,1,13850⟩,⟨0,2,14592⟩,⟨0,3,6241⟩,⟨0,4,22201⟩,⟨1,2,3136⟩,⟨1,3,16473⟩,⟨1,4,513⟩,⟨2,3,8864⟩,⟨2,4,8864⟩,⟨3,4,31578⟩]⟩,
  ⟨1641550752,[⟨0,1,8864⟩,⟨0,2,16473⟩,⟨0,3,3136⟩,⟨0,5,22201⟩,⟨1,2,6241⟩,⟨1,3,14592⟩,⟨1,5,513⟩,⟨2,3,13850⟩,⟨2,5,8864⟩,⟨3,5,31578⟩]⟩,
  ⟨1641550752,[⟨0,1,8864⟩,⟨0,2,513⟩,⟨0,4,3136⟩,⟨0,5,6241⟩,⟨1,2,22201⟩,⟨1,4,14592⟩,⟨1,5,16473⟩,⟨2,4,13850⟩,⟨2,5,8864⟩,⟨4,5,31578⟩]⟩]

private theorem proof54 : SixCacheGram (decks 54) ∧ SixWeightCacheValid sixArchive54Rows (decks 54) := by decide +kernel

private def frame54 : CertifiedSixFrame (decks 54) := ⟨sixArchive54Rows,proof54.1,proof54.2⟩

private def sixArchive55Rows : Fin 6→SixWeightRow := ![
  ⟨5997290112,[⟨0,3,19321⟩,⟨1,3,1425⟩,⟨2,3,8096⟩]⟩,
  ⟨5997290112,[⟨0,4,7921⟩,⟨1,4,12825⟩,⟨2,4,8096⟩]⟩,
  ⟨11994580224,[⟨0,5,800⟩,⟨1,5,7296⟩,⟨2,5,6325⟩]⟩,
  ⟨1499322528,[⟨0,1,12650⟩,⟨0,2,14592⟩,⟨0,3,7921⟩,⟨0,4,19321⟩,⟨1,2,1600⟩,⟨1,3,12825⟩,⟨1,4,1425⟩,⟨2,3,8096⟩,⟨2,4,8096⟩,⟨3,4,28842⟩]⟩,
  ⟨1499322528,[⟨0,1,8096⟩,⟨0,2,12825⟩,⟨0,3,1600⟩,⟨0,5,19321⟩,⟨1,2,7921⟩,⟨1,3,14592⟩,⟨1,5,1425⟩,⟨2,3,12650⟩,⟨2,5,8096⟩,⟨3,5,28842⟩]⟩,
  ⟨1499322528,[⟨0,1,8096⟩,⟨0,2,1425⟩,⟨0,4,1600⟩,⟨0,5,7921⟩,⟨1,2,19321⟩,⟨1,4,14592⟩,⟨1,5,12825⟩,⟨2,4,12650⟩,⟨2,5,8096⟩,⟨4,5,28842⟩]⟩]

private theorem proof55 : SixCacheGram (decks 55) ∧ SixWeightCacheValid sixArchive55Rows (decks 55) := by decide +kernel

private def frame55 : CertifiedSixFrame (decks 55) := ⟨sixArchive55Rows,proof55.1,proof55.2⟩

private def sixArchive56Rows : Fin 6→SixWeightRow := ![
  ⟨25494409152,[⟨0,3,6075⟩,⟨1,3,3724⟩,⟨2,3,3824⟩]⟩,
  ⟨25494409152,[⟨0,4,7500⟩,⟨1,4,2299⟩,⟨2,4,3824⟩]⟩,
  ⟨25494409152,[⟨0,5,48⟩,⟨1,5,7600⟩,⟨2,5,5975⟩]⟩,
  ⟨6373602288,[⟨0,1,5975⟩,⟨0,2,7600⟩,⟨0,3,7500⟩,⟨0,4,6075⟩,⟨1,2,48⟩,⟨1,3,2299⟩,⟨1,4,3724⟩,⟨2,3,3824⟩,⟨2,4,3824⟩,⟨3,4,13623⟩]⟩,
  ⟨6373602288,[⟨0,1,3824⟩,⟨0,2,2299⟩,⟨0,3,48⟩,⟨0,5,6075⟩,⟨1,2,7500⟩,⟨1,3,7600⟩,⟨1,5,3724⟩,⟨2,3,5975⟩,⟨2,5,3824⟩,⟨3,5,13623⟩]⟩,
  ⟨6373602288,[⟨0,1,3824⟩,⟨0,2,3724⟩,⟨0,4,48⟩,⟨0,5,7500⟩,⟨1,2,6075⟩,⟨1,4,7600⟩,⟨1,5,2299⟩,⟨2,4,5975⟩,⟨2,5,3824⟩,⟨4,5,13623⟩]⟩]

private theorem proof56 : SixCacheGram (decks 56) ∧ SixWeightCacheValid sixArchive56Rows (decks 56) := by decide +kernel

private def frame56 : CertifiedSixFrame (decks 56) := ⟨sixArchive56Rows,proof56.1,proof56.2⟩

private def sixArchive57Rows : Fin 6→SixWeightRow := ![
  ⟨4041652032,[⟨0,3,13924⟩,⟨1,3,57⟩,⟨2,3,5456⟩]⟩,
  ⟨4041652032,[⟨0,4,2809⟩,⟨1,4,11172⟩,⟨2,4,5456⟩]⟩,
  ⟨4041652032,[⟨0,5,2704⟩,⟨1,5,8208⟩,⟨2,5,8525⟩]⟩,
  ⟨1010413008,[⟨0,1,8525⟩,⟨0,2,8208⟩,⟨0,3,2809⟩,⟨0,4,13924⟩,⟨1,2,2704⟩,⟨1,3,11172⟩,⟨1,4,57⟩,⟨2,3,5456⟩,⟨2,4,5456⟩,⟨3,4,19437⟩]⟩,
  ⟨1010413008,[⟨0,1,5456⟩,⟨0,2,11172⟩,⟨0,3,2704⟩,⟨0,5,13924⟩,⟨1,2,2809⟩,⟨1,3,8208⟩,⟨1,5,57⟩,⟨2,3,8525⟩,⟨2,5,5456⟩,⟨3,5,19437⟩]⟩,
  ⟨1010413008,[⟨0,1,5456⟩,⟨0,2,57⟩,⟨0,4,2704⟩,⟨0,5,2809⟩,⟨1,2,13924⟩,⟨1,4,8208⟩,⟨1,5,11172⟩,⟨2,4,8525⟩,⟨2,5,5456⟩,⟨4,5,19437⟩]⟩]

private theorem proof57 : SixCacheGram (decks 57) ∧ SixWeightCacheValid sixArchive57Rows (decks 57) := by decide +kernel

private def frame57 : CertifiedSixFrame (decks 57) := ⟨sixArchive57Rows,proof57.1,proof57.2⟩

private def sixArchive58Rows : Fin 6→SixWeightRow := ![
  ⟨9161868096,[⟨0,3,13225⟩,⟨1,3,18468⟩,⟨2,3,12368⟩]⟩,
  ⟨9161868096,[⟨0,4,28900⟩,⟨1,4,2793⟩,⟨2,4,12368⟩]⟩,
  ⟨9161868096,[⟨0,5,1936⟩,⟨1,5,22800⟩,⟨2,5,19325⟩]⟩,
  ⟨2290467024,[⟨0,1,19325⟩,⟨0,2,22800⟩,⟨0,3,28900⟩,⟨0,4,13225⟩,⟨1,2,1936⟩,⟨1,3,2793⟩,⟨1,4,18468⟩,⟨2,3,12368⟩,⟨2,4,12368⟩,⟨3,4,44061⟩]⟩,
  ⟨2290467024,[⟨0,1,12368⟩,⟨0,2,2793⟩,⟨0,3,1936⟩,⟨0,5,13225⟩,⟨1,2,28900⟩,⟨1,3,22800⟩,⟨1,5,18468⟩,⟨2,3,19325⟩,⟨2,5,12368⟩,⟨3,5,44061⟩]⟩,
  ⟨2290467024,[⟨0,1,12368⟩,⟨0,2,18468⟩,⟨0,4,1936⟩,⟨0,5,28900⟩,⟨1,2,13225⟩,⟨1,4,22800⟩,⟨1,5,2793⟩,⟨2,4,19325⟩,⟨2,5,12368⟩,⟨4,5,44061⟩]⟩]

private theorem proof58 : SixCacheGram (decks 58) ∧ SixWeightCacheValid sixArchive58Rows (decks 58) := by decide +kernel

private def frame58 : CertifiedSixFrame (decks 58) := ⟨sixArchive58Rows,proof58.1,proof58.2⟩

private def sixArchive59Rows : Fin 6→SixWeightRow := ![
  ⟨3757195584,[⟨0,3,12769⟩,⟨1,3,228⟩,⟨2,3,5072⟩]⟩,
  ⟨3757195584,[⟨0,4,3364⟩,⟨1,4,9633⟩,⟨2,4,5072⟩]⟩,
  ⟨3757195584,[⟨0,5,1936⟩,⟨1,5,8208⟩,⟨2,5,7925⟩]⟩,
  ⟨939298896,[⟨0,1,7925⟩,⟨0,2,8208⟩,⟨0,3,3364⟩,⟨0,4,12769⟩,⟨1,2,1936⟩,⟨1,3,9633⟩,⟨1,4,228⟩,⟨2,3,5072⟩,⟨2,4,5072⟩,⟨3,4,18069⟩]⟩,
  ⟨939298896,[⟨0,1,5072⟩,⟨0,2,9633⟩,⟨0,3,1936⟩,⟨0,5,12769⟩,⟨1,2,3364⟩,⟨1,3,8208⟩,⟨1,5,228⟩,⟨2,3,7925⟩,⟨2,5,5072⟩,⟨3,5,18069⟩]⟩,
  ⟨939298896,[⟨0,1,5072⟩,⟨0,2,228⟩,⟨0,4,1936⟩,⟨0,5,3364⟩,⟨1,2,12769⟩,⟨1,4,8208⟩,⟨1,5,9633⟩,⟨2,4,7925⟩,⟨2,5,5072⟩,⟨4,5,18069⟩]⟩]

private theorem proof59 : SixCacheGram (decks 59) ∧ SixWeightCacheValid sixArchive59Rows (decks 59) := by decide +kernel

private def frame59 : CertifiedSixFrame (decks 59) := ⟨sixArchive59Rows,proof59.1,proof59.2⟩

private def sixArchive61Rows : Fin 6→SixWeightRow := ![
  ⟨3046054464,[⟨0,3,7744⟩,⟨1,3,2793⟩,⟨2,3,4112⟩]⟩,
  ⟨3046054464,[⟨0,4,6889⟩,⟨1,4,3648⟩,⟨2,4,4112⟩]⟩,
  ⟨3046054464,[⟨0,5,16⟩,⟨1,5,8208⟩,⟨2,5,6425⟩]⟩,
  ⟨761513616,[⟨0,1,6425⟩,⟨0,2,8208⟩,⟨0,3,6889⟩,⟨0,4,7744⟩,⟨1,2,16⟩,⟨1,3,3648⟩,⟨1,4,2793⟩,⟨2,3,4112⟩,⟨2,4,4112⟩,⟨3,4,14649⟩]⟩,
  ⟨761513616,[⟨0,1,4112⟩,⟨0,2,3648⟩,⟨0,3,16⟩,⟨0,5,7744⟩,⟨1,2,6889⟩,⟨1,3,8208⟩,⟨1,5,2793⟩,⟨2,3,6425⟩,⟨2,5,4112⟩,⟨3,5,14649⟩]⟩,
  ⟨761513616,[⟨0,1,4112⟩,⟨0,2,2793⟩,⟨0,4,16⟩,⟨0,5,6889⟩,⟨1,2,7744⟩,⟨1,4,8208⟩,⟨1,5,3648⟩,⟨2,4,6425⟩,⟨2,5,4112⟩,⟨4,5,14649⟩]⟩]

private theorem proof61 : SixCacheGram (decks 61) ∧ SixWeightCacheValid sixArchive61Rows (decks 61) := by decide +kernel

private def frame61 : CertifiedSixFrame (decks 61) := ⟨sixArchive61Rows,proof61.1,proof61.2⟩

private def sixArchive62Rows : Fin 6→SixWeightRow := ![
  ⟨3046054464,[⟨0,3,6889⟩,⟨1,3,3648⟩,⟨2,3,4112⟩]⟩,
  ⟨3046054464,[⟨0,4,7744⟩,⟨1,4,2793⟩,⟨2,4,4112⟩]⟩,
  ⟨3046054464,[⟨0,5,16⟩,⟨1,5,8208⟩,⟨2,5,6425⟩]⟩,
  ⟨761513616,[⟨0,1,6425⟩,⟨0,2,8208⟩,⟨0,3,7744⟩,⟨0,4,6889⟩,⟨1,2,16⟩,⟨1,3,2793⟩,⟨1,4,3648⟩,⟨2,3,4112⟩,⟨2,4,4112⟩,⟨3,4,14649⟩]⟩,
  ⟨761513616,[⟨0,1,4112⟩,⟨0,2,2793⟩,⟨0,3,16⟩,⟨0,5,6889⟩,⟨1,2,7744⟩,⟨1,3,8208⟩,⟨1,5,3648⟩,⟨2,3,6425⟩,⟨2,5,4112⟩,⟨3,5,14649⟩]⟩,
  ⟨761513616,[⟨0,1,4112⟩,⟨0,2,3648⟩,⟨0,4,16⟩,⟨0,5,7744⟩,⟨1,2,6889⟩,⟨1,4,8208⟩,⟨1,5,2793⟩,⟨2,4,6425⟩,⟨2,5,4112⟩,⟨4,5,14649⟩]⟩]

private theorem proof62 : SixCacheGram (decks 62) ∧ SixWeightCacheValid sixArchive62Rows (decks 62) := by decide +kernel

private def frame62 : CertifiedSixFrame (decks 62) := ⟨sixArchive62Rows,proof62.1,proof62.2⟩

private def sixArchive65Rows : Fin 6→SixWeightRow := ![
  ⟨1445986944,[⟨0,3,4489⟩,⟨1,3,513⟩,⟨2,3,1952⟩]⟩,
  ⟨1445986944,[⟨0,4,2209⟩,⟨1,4,2793⟩,⟨2,4,1952⟩]⟩,
  ⟨2891973888,[⟨0,5,128⟩,⟨1,5,1824⟩,⟨2,5,1525⟩]⟩,
  ⟨361496736,[⟨0,1,3050⟩,⟨0,2,3648⟩,⟨0,3,2209⟩,⟨0,4,4489⟩,⟨1,2,256⟩,⟨1,3,2793⟩,⟨1,4,513⟩,⟨2,3,1952⟩,⟨2,4,1952⟩,⟨3,4,6954⟩]⟩,
  ⟨361496736,[⟨0,1,1952⟩,⟨0,2,2793⟩,⟨0,3,256⟩,⟨0,5,4489⟩,⟨1,2,2209⟩,⟨1,3,3648⟩,⟨1,5,513⟩,⟨2,3,3050⟩,⟨2,5,1952⟩,⟨3,5,6954⟩]⟩,
  ⟨361496736,[⟨0,1,1952⟩,⟨0,2,513⟩,⟨0,4,256⟩,⟨0,5,2209⟩,⟨1,2,4489⟩,⟨1,4,3648⟩,⟨1,5,2793⟩,⟨2,4,3050⟩,⟨2,5,1952⟩,⟨4,5,6954⟩]⟩]

private theorem proof65 : SixCacheGram (decks 65) ∧ SixWeightCacheValid sixArchive65Rows (decks 65) := by decide +kernel

private def frame65 : CertifiedSixFrame (decks 65) := ⟨sixArchive65Rows,proof65.1,proof65.2⟩

private def sixArchive66Rows : Fin 6→SixWeightRow := ![
  ⟨1339315776,[⟨0,3,3721⟩,⟨1,3,912⟩,⟨2,3,1808⟩]⟩,
  ⟨1339315776,[⟨0,4,16⟩,⟨1,4,4617⟩,⟨2,4,1808⟩]⟩,
  ⟨1339315776,[⟨0,5,2704⟩,⟨1,5,912⟩,⟨2,5,2825⟩]⟩,
  ⟨334828944,[⟨0,1,2825⟩,⟨0,2,912⟩,⟨0,3,16⟩,⟨0,4,3721⟩,⟨1,2,2704⟩,⟨1,3,4617⟩,⟨1,4,912⟩,⟨2,3,1808⟩,⟨2,4,1808⟩,⟨3,4,6441⟩]⟩,
  ⟨334828944,[⟨0,1,1808⟩,⟨0,2,4617⟩,⟨0,3,2704⟩,⟨0,5,3721⟩,⟨1,2,16⟩,⟨1,3,912⟩,⟨1,5,912⟩,⟨2,3,2825⟩,⟨2,5,1808⟩,⟨3,5,6441⟩]⟩,
  ⟨334828944,[⟨0,1,1808⟩,⟨0,2,912⟩,⟨0,4,2704⟩,⟨0,5,16⟩,⟨1,2,3721⟩,⟨1,4,912⟩,⟨1,5,4617⟩,⟨2,4,2825⟩,⟨2,5,1808⟩,⟨4,5,6441⟩]⟩]

private theorem proof66 : SixCacheGram (decks 66) ∧ SixWeightCacheValid sixArchive66Rows (decks 66) := by decide +kernel

private def frame66 : CertifiedSixFrame (decks 66) := ⟨sixArchive66Rows,proof66.1,proof66.2⟩

private def sixArchive69Rows : Fin 6→SixWeightRow := ![
  ⟨1445986944,[⟨0,3,2209⟩,⟨1,3,2793⟩,⟨2,3,1952⟩]⟩,
  ⟨1445986944,[⟨0,4,4489⟩,⟨1,4,513⟩,⟨2,4,1952⟩]⟩,
  ⟨2891973888,[⟨0,5,128⟩,⟨1,5,1824⟩,⟨2,5,1525⟩]⟩,
  ⟨361496736,[⟨0,1,3050⟩,⟨0,2,3648⟩,⟨0,3,4489⟩,⟨0,4,2209⟩,⟨1,2,256⟩,⟨1,3,513⟩,⟨1,4,2793⟩,⟨2,3,1952⟩,⟨2,4,1952⟩,⟨3,4,6954⟩]⟩,
  ⟨361496736,[⟨0,1,1952⟩,⟨0,2,513⟩,⟨0,3,256⟩,⟨0,5,2209⟩,⟨1,2,4489⟩,⟨1,3,3648⟩,⟨1,5,2793⟩,⟨2,3,3050⟩,⟨2,5,1952⟩,⟨3,5,6954⟩]⟩,
  ⟨361496736,[⟨0,1,1952⟩,⟨0,2,2793⟩,⟨0,4,256⟩,⟨0,5,4489⟩,⟨1,2,2209⟩,⟨1,4,3648⟩,⟨1,5,513⟩,⟨2,4,3050⟩,⟨2,5,1952⟩,⟨4,5,6954⟩]⟩]

private theorem proof69 : SixCacheGram (decks 69) ∧ SixWeightCacheValid sixArchive69Rows (decks 69) := by decide +kernel

private def frame69 : CertifiedSixFrame (decks 69) := ⟨sixArchive69Rows,proof69.1,proof69.2⟩

private def sixArchive70Rows : Fin 6→SixWeightRow := ![
  ⟨19923803712,[⟨0,3,41⟩,⟨2,3,16⟩]⟩,
  ⟨485946432,[⟨0,4,256⟩,⟨1,4,1425⟩,⟨2,4,656⟩]⟩,
  ⟨485946432,[⟨0,5,400⟩,⟨1,5,912⟩,⟨2,5,1025⟩]⟩,
  ⟨121486608,[⟨0,1,1025⟩,⟨0,2,912⟩,⟨0,3,256⟩,⟨0,4,1681⟩,⟨1,2,400⟩,⟨1,3,1425⟩,⟨2,3,656⟩,⟨2,4,656⟩,⟨3,4,2337⟩]⟩,
  ⟨121486608,[⟨0,1,656⟩,⟨0,2,1425⟩,⟨0,3,400⟩,⟨0,5,1681⟩,⟨1,2,256⟩,⟨1,3,912⟩,⟨2,3,1025⟩,⟨2,5,656⟩,⟨3,5,2337⟩]⟩,
  ⟨121486608,[⟨0,1,656⟩,⟨0,4,400⟩,⟨0,5,256⟩,⟨1,2,1681⟩,⟨1,4,912⟩,⟨1,5,1425⟩,⟨2,4,1025⟩,⟨2,5,656⟩,⟨4,5,2337⟩]⟩]

private theorem proof70 : SixCacheGram (decks 70) ∧ SixWeightCacheValid sixArchive70Rows (decks 70) := by decide +kernel

private def frame70 : CertifiedSixFrame (decks 70) := ⟨sixArchive70Rows,proof70.1,proof70.2⟩

def certifiedSixPart00 (i : ℕ) : Option (CertifiedSixFrame (decks i)) :=
  (if i < 50 then (if i < 39 then (if i < 10 then (if i < 6 then (if i < 2 then (if eq : i=0 then some (eq.symm ▸ frame0) else none) else (if eq : i=2 then some (eq.symm ▸ frame2) else none)) else (if i < 9 then (if eq : i=6 then some (eq.symm ▸ frame6) else none) else (if eq : i=9 then some (eq.symm ▸ frame9) else none))) else (if i < 14 then (if i < 13 then (if eq : i=10 then some (eq.symm ▸ frame10) else none) else (if eq : i=13 then some (eq.symm ▸ frame13) else none)) else (if i < 21 then (if eq : i=14 then some (eq.symm ▸ frame14) else none) else (if eq : i=21 then some (eq.symm ▸ frame21) else none)))) else (if i < 45 then (if i < 42 then (if i < 41 then (if eq : i=39 then some (eq.symm ▸ frame39) else none) else (if eq : i=41 then some (eq.symm ▸ frame41) else none)) else (if i < 44 then (if eq : i=42 then some (eq.symm ▸ frame42) else none) else (if eq : i=44 then some (eq.symm ▸ frame44) else none))) else (if i < 48 then (if i < 46 then (if eq : i=45 then some (eq.symm ▸ frame45) else none) else (if eq : i=46 then some (eq.symm ▸ frame46) else none)) else (if i < 49 then (if eq : i=48 then some (eq.symm ▸ frame48) else none) else (if eq : i=49 then some (eq.symm ▸ frame49) else none))))) else (if i < 58 then (if i < 54 then (if i < 52 then (if i < 51 then (if eq : i=50 then some (eq.symm ▸ frame50) else none) else (if eq : i=51 then some (eq.symm ▸ frame51) else none)) else (if i < 53 then (if eq : i=52 then some (eq.symm ▸ frame52) else none) else (if eq : i=53 then some (eq.symm ▸ frame53) else none))) else (if i < 56 then (if i < 55 then (if eq : i=54 then some (eq.symm ▸ frame54) else none) else (if eq : i=55 then some (eq.symm ▸ frame55) else none)) else (if i < 57 then (if eq : i=56 then some (eq.symm ▸ frame56) else none) else (if eq : i=57 then some (eq.symm ▸ frame57) else none)))) else (if i < 65 then (if i < 61 then (if i < 59 then (if eq : i=58 then some (eq.symm ▸ frame58) else none) else (if eq : i=59 then some (eq.symm ▸ frame59) else none)) else (if i < 62 then (if eq : i=61 then some (eq.symm ▸ frame61) else none) else (if eq : i=62 then some (eq.symm ▸ frame62) else none))) else (if i < 69 then (if i < 66 then (if eq : i=65 then some (eq.symm ▸ frame65) else none) else (if eq : i=66 then some (eq.symm ▸ frame66) else none)) else (if i < 70 then (if eq : i=69 then some (eq.symm ▸ frame69) else none) else (if eq : i=70 then some (eq.symm ▸ frame70) else none))))))

end VolumePaper.PairEnd.SixExplicitCore.Data
