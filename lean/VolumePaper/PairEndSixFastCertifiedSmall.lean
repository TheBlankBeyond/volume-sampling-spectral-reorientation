import VolumePaper.PairEndSixFastCert00
import VolumePaper.PairEndSixFastCert01
import VolumePaper.PairEndSixFastCert02
import VolumePaper.PairEndSixFastCert03
import VolumePaper.PairEndSixFastCert04
import VolumePaper.PairEndSixFastCert05
import VolumePaper.PairEndSixFastCert06
import VolumePaper.PairEndSixFastCert07
import VolumePaper.PairEndSixFastCert08
import VolumePaper.PairEndSixFastCert09

namespace VolumePaper.PairEnd.SixExplicitCore.Data
open Matrix
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open VolumePaper.Model
theorem six_cached_certified_small
    (five : ∀ w : Fin 5→ℝ,(∀i,0<w i) → fiveDirectConstant<rho w 2)
    (v : Fin 6→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : v 2+v 3+v 4+v 5=1) (b : v 1≤42) : (5:ℝ)/6<rho v 2 := by
  apply actual_six_forest decks five ?_ v vp ord mass b
  intro z Hz
  simp only [cuts,FiveSpectral.adjacentSlabs,List.mem_cons,List.not_mem_nil,or_false] at Hz
  rcases Hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨f00t0,sixCachedTree_sound decks certifiedSixDeck _ f00t0 fastRoot00⟩
  · exact ⟨f01t0,sixCachedTree_sound decks certifiedSixDeck _ f01t0 fastRoot01⟩
  · exact ⟨f02t0,sixCachedTree_sound decks certifiedSixDeck _ f02t0 fastRoot02⟩
  · exact ⟨f03t0,sixCachedTree_sound decks certifiedSixDeck _ f03t0 fastRoot03⟩
  · exact ⟨f04t0,sixCachedTree_sound decks certifiedSixDeck _ f04t0 fastRoot04⟩
  · exact ⟨f05t0,sixCachedTree_sound decks certifiedSixDeck _ f05t0 fastRoot05⟩
  · exact ⟨f06t0,sixCachedTree_sound decks certifiedSixDeck _ f06t0 fastRoot06⟩
  · exact ⟨f07t0,sixCachedTree_sound decks certifiedSixDeck _ f07t0 fastRoot07⟩
  · exact ⟨f08t0,sixCachedTree_sound decks certifiedSixDeck _ f08t0 fastRoot08⟩
  · exact ⟨f09t0,sixCachedTree_sound decks certifiedSixDeck _ f09t0 fastRoot09⟩

end VolumePaper.PairEnd.SixExplicitCore.Data
