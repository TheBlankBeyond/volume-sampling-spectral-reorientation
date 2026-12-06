import VolumePaper.PairEndFiveTemplateFastCatalog
import VolumePaper.PairEndFiveTemplateFastSound
import VolumePaper.PairEndFiveSpectralDecks

namespace VolumePaper.PairEnd.FiveTemplateFast
open FiveGroupedAnalytic FiveGroupedAnalytic.Raw
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def source (trained : Bool) (idx : Nat) : List (Fin 5→ℤ) :=
  (if trained then FiveSpectral.trainedReflectionDeck else FiveSpectral.fullReflectionDeck)[idx]?.getD []

theorem sourceTables (trained : Bool) :
    (table trained).all (fun p => decide (p.2.deck=(source trained p.1).map Five.ofFun))=true := by
  cases trained <;> decide +kernel

theorem source_link (trained : Bool) (idx : Nat) (e : Entry) (found : lookup trained idx=some e) :
    e.deck.map Five.get=source trained idx := by
  have mem : (idx,e)∈table trained := by
    obtain ⟨l,r,E,_⟩ := List.lookup_eq_some_iff.mp found
    rw [E];simp
  have E := of_decide_eq_true ((List.all_eq_true.mp (sourceTables trained)) (idx,e) mem)
  change e.deck=(source trained idx).map Five.ofFun at E
  rw [E,List.map_map]
  have H : (Five.get (α:=ℤ)) ∘ Five.ofFun=id := by funext f;exact get_ofFun f
  rw [H,List.map_id]

def check (B : FiveSpectral.Box) (trained : Bool) (idx : Nat) (m n : ℤ) : Bool :=
  checkRaw (IntegerTarget.rawBox B) trained idx m n

theorem raw_sound (B : Raw.Box) (trained : Bool) (idx : Nat) (m n : ℤ)
    (pass : checkRaw B trained idx m n=true) :
    FiveDeck.accept (FiveSpectral.deckBox (Raw.box B)) ((m:ℚ)/n) (source trained idx)=true := by
  unfold checkRaw at pass
  split at pass
  · contradiction
  · rename_i e E
    rw [←source_link trained idx e E]
    exact checkRows_sound e B m n pass

theorem check_sound (B : FiveSpectral.Box) (trained : Bool) (idx : Nat) (m n : ℤ)
    (pass : check B trained idx m n=true) :
    FiveDeck.accept (FiveSpectral.deckBox B) ((m:ℚ)/n) (source trained idx)=true :=
  raw_sound (IntegerTarget.rawBox B) trained idx m n pass

end VolumePaper.PairEnd.FiveTemplateFast


