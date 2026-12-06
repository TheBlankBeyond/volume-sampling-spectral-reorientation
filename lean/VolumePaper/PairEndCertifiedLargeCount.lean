import VolumePaper.PairEndOnsetPhysical
import VolumePaper.PairEndLargeCountBracket

namespace VolumePaper.PairEnd
open VolumePaper.Model

theorem certified_compact_large : CompactLargeLower := by
  intro m h v vp ord mass heads
  exact DirectCover.Onset.compact_finite_tail_onset_padded (N:=m+2) h le_rfl v vp ord mass heads

theorem unrestricted_balanced_direct_from_fortyfive {n : ℕ} (n45 : 45≤n) :
    let d := ((n:ℝ)-4+(n:ℝ)*FixedEnd.PairLocal.balancedFrameRoot n)/(3*((n:ℝ)-2))
    C n 2=d ∧ (∀ v : Fin n→ℝ,(∀i,0<v i) → d<rho v 2) ∧
    Filter.Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (Nat.sub_le n 2)) t) 2)
      (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds d) :=
  conditional_fortyfive_exact certified_compact_large n45

#print axioms certified_compact_large
#print axioms unrestricted_balanced_direct_from_fortyfive
end VolumePaper.PairEnd
