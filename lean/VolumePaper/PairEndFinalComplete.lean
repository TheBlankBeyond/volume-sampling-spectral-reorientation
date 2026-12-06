import VolumePaper.PairEndCertifiedSmallCountAssembly
import VolumePaper.PairEndCertifiedLargeCount
import VolumePaper.PairEndResultAssembly
import VolumePaper.PairEndFiveRecoveredComplete
import VolumePaper.PairEndSixFastCertifiedSmall
import VolumePaper.PairEndSevenCappedPhysical
import VolumePaper.PairEndFastBlock10Physical
import VolumePaper.PairEndFastBlock13Physical
import VolumePaper.PairEndFastBlock16Physical
import VolumePaper.PairEndFastBlock19Physical

namespace VolumePaper.PairEnd
open Finset VolumePaper.Model VolumePaper.PairTail DirectCover
open scoped BigOperators
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem final_five_strict : ∀ v : Fin 5 → ℝ, (∀ i, 0 < v i) → fiveDirectConstant < rho v 2 :=
  FiveSpectral.Assembled.unrestricted_five_exact.2.1

theorem final_six_small : SixCertifiedSmall := by
  intro v vp ord mass b
  exact SixExplicitCore.Data.six_cached_certified_small final_five_strict v vp ord mass b

theorem final_seven : PaddedSmallCompact 7 42 := by
  intro r small round v vp ord mass bb
  exact FiniteCompact.compact_seven_capped small round v vp ord (by simpa [spectralTail] using mass)
    (by simpa [spectralPoint] using bb)

theorem final_ten : PaddedSmallCompact 10 21 := by
  intro r small round v vp ord mass bb
  exact FiniteCompact.compact_fast_block10 small round v vp ord (by simpa [spectralTail] using mass)
    (by simpa [spectralPoint] using bb)

theorem final_thirteen : PaddedSmallCompact 13 21 := by
  intro r small round v vp ord mass bb
  exact FiniteCompact.compact_fast_block13 small round v vp ord (by simpa [spectralTail] using mass)
    (by simpa [spectralPoint] using bb)

theorem final_sixteen : PaddedSmallCompact 16 21 := by
  intro r small round v vp ord mass bb
  exact FiniteCompact.compact_fast_block16 small round v vp ord (by simpa [spectralTail] using mass)
    (by simpa [spectralPoint] using bb)

theorem final_nineteen : PaddedSmallCompact 19 21 := by
  intro r small round v vp ord mass bb
  exact FiniteCompact.compact_fast_block19 small round v vp ord (by simpa [spectralTail] using mass)
    (by simpa [spectralPoint] using bb)

theorem final_small_count : SmallCountCompactLower :=
  certified_small_count_assembly final_five_strict final_six_small final_seven final_ten
    final_thirteen final_sixteen final_nineteen

theorem final_direct_comparison :
    ((∀ n : ℕ,4≤n →
        7/9+2/(9*(roundedTailCount (n-2):ℝ))≤C n 2 ∧
        C n 2≤7/9+2/(9*((n:ℝ)-2))) ∧ C 3 2=1) ∧
    (∀ {m : ℕ→ℕ} (v : ∀j,Fin (2+(m j+1))→ℝ),
      (∀ j i,0<v j i) → (∀ j,Antitone (v j)) →
      Filter.Tendsto (fun j => (m j:ℝ)+1) Filter.atTop Filter.atTop →
      let M := fun j => (m j:ℝ)+1
      let A := fun j => v j ((0:Fin (m j+1)).natAdd 2)/S₂ (v j)
      let b := fun j => v j ((Fin.last 1).castAdd (m j+1))/S₂ (v j)
      (Filter.Tendsto (fun j => rho (v j) 2) Filter.atTop (nhds (7/9)) ↔
        Filter.Tendsto b Filter.atTop Filter.atTop ∧ Filter.Tendsto A Filter.atTop (nhds 0)) ∧
      (Filter.Tendsto (fun j => M j*(rho (v j) 2-(7/9+2/(9*M j)))) Filter.atTop (nhds 0) ↔
        Filter.Tendsto (fun j => b j/M j) Filter.atTop Filter.atTop ∧
        Filter.Tendsto (fun j => M j*A j) Filter.atTop (nhds 1))) ∧
    Asymptotics.IsBigO Filter.atTop (fun n : ℕ=>C n 2-(7/9+2/(9*((n:ℝ)-2))))
      (fun n : ℕ=>((n:ℝ)-2)⁻¹^2) :=
  direct_pair_comparison_assembly final_small_count certified_compact_large

theorem final_exact_pair_families : DirectFinitePairFamilies ∧ InverseFinitePairFamilies ∧
    C 4 2=(3+Real.sqrt 5)/6 ∧ C 5 2=fiveDirectConstant ∧
    (∀ v : Fin 5→ℝ,(∀i,0<v i) → fiveDirectConstant<rho v 2) :=
  exact_finite_pair_family_assembly final_small_count certified_compact_large
    FiveSpectral.Assembled.unrestricted_five_exact.1 final_five_strict

#print axioms final_direct_comparison
#print axioms final_exact_pair_families
end
end VolumePaper.PairEnd
