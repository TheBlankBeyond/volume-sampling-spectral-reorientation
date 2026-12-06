import VolumePaper.PairEndSixCachedLeaf

namespace VolumePaper.PairEnd.SixExplicitCore
open VolumePaper.Model DirectCover DirectCover.FiniteCompact

structure CertifiedSixFrame (T : Matrix (Fin 3) (Fin 3) ℤ) where
  rows : Fin 6→SixWeightRow
  gram : SixCacheGram T
  valid : SixWeightCacheValid rows T

abbrev SixFrameLookup (decks : ℕ→Matrix (Fin 3) (Fin 3) ℤ) :=
  (i : ℕ)→Option (CertifiedSixFrame (decks i))

def sixCachedTree (decks : ℕ→Matrix (Fin 3) (Fin 3) ℤ) (cache : SixFrameLookup decks)
    (B : FiveBox) : CoverTree→Bool
  | .existing leaf => integralFiveCheck 1 leaf B
  | .six i K =>
    let C := fiveClip 1 B
    match cache i with
    | some frame => sixCachedUse C frame.rows K
    | none => useSix C (decks i) K
  | .thin =>
    let C := fiveClip 1 B
    decide (1000*(S-C.base.a0-C.base.j0-C.f0)≤S)
  | .branch ax l r =>
    let C := fiveClip 1 B
    sixCachedTree decks cache (fiveChild C ax true) l && sixCachedTree decks cache (fiveChild C ax false) r

theorem sixCachedTree_sound (decks : ℕ→Matrix (Fin 3) (Fin 3) ℤ) (cache : SixFrameLookup decks)
    (B : FiveBox) (T : CoverTree) (checked : sixCachedTree decks cache B T=true) : checkSix decks B T=true := by
  induction T generalizing B with
  | existing => exact checked
  | thin => exact checked
  | six i K =>
    change useSix (fiveClip 1 B) (decks i) K=true
    cases e : cache i with
    | none => simpa only [sixCachedTree,e] using checked
    | some frame =>
      exact sixCachedUse_sound _ _ _ _ frame.gram frame.valid (by simpa only [sixCachedTree,e] using checked)
  | branch ax l r il ir =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp checked
    exact checkSix_branch decks B ax l r (il _ a) (ir _ b)

theorem sixCachedTree_at_eq (decks : ℕ→Matrix (Fin 3) (Fin 3) ℤ) (cache : SixFrameLookup decks)
    (A B : FiveBox) (T : CoverTree) (h : A=B) (proof : sixCachedTree decks cache A T=true) :
    sixCachedTree decks cache B T=true := h ▸ proof

theorem sixCachedTree_branch_bounds (decks : ℕ→Matrix (Fin 3) (Fin 3) ℤ) (cache : SixFrameLookup decks)
    (B A C : FiveBox) (ax : Option DirectCover.Axis) (l r : CoverTree)
    (left : A=fiveChild (fiveClip 1 B) ax true) (right : C=fiveChild (fiveClip 1 B) ax false)
    (lc : sixCachedTree decks cache A l=true) (rc : sixCachedTree decks cache C r=true) :
    sixCachedTree decks cache B (.branch ax l r)=true := Bool.and_eq_true_iff.mpr
      ⟨sixCachedTree_at_eq decks cache A _ l left lc,sixCachedTree_at_eq decks cache C _ r right rc⟩

#print axioms sixCachedTree_sound
end VolumePaper.PairEnd.SixExplicitCore
