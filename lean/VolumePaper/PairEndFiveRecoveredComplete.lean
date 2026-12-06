import VolumePaper.PairEndFiveRecoveredSlab00
import VolumePaper.PairEndFiveRecoveredSlab01
import VolumePaper.PairEndFiveRecoveredSlab02
import VolumePaper.PairEndFiveRecoveredSlab03
import VolumePaper.PairEndFiveRecoveredSlab04
import VolumePaper.PairEndFiveRecoveredSlab05
import VolumePaper.PairEndFiveRecoveredSlab06
import VolumePaper.PairEndFiveRecoveredSlab07
import VolumePaper.PairEndFiveRecoveredSlab08
import VolumePaper.PairEndFiveRecoveredSlab09
import VolumePaper.PairEndFiveRecoveredSlab10
import VolumePaper.PairEndFiveRecoveredSlab11
import VolumePaper.PairEndFiveRecoveredSlab12
import VolumePaper.PairEndFiveCertifiedConclusion

namespace VolumePaper.PairEnd.FiveSpectral.Assembled
open VolumePaper.Model Filter
open scoped Topology

theorem signed_roots : PhysicalConclusion.Roots := ⟨root00_00,root00_01,root01_00,root02_00,root03_00,root04_00,root05_00,root06_00,root07_00,root08_00,root09_00,root10_00,root11_00,root11_01,root12_00,root12_01⟩


abbrev cuts := PhysicalConclusion.cuts

theorem all_slabs (z : ℤ×ℤ) (hz : z∈adjacentSlabs 333333333 cuts) :
    OriginalLower fiveDirectConstant (slab z.1 z.2) := PhysicalConclusion.all_slabs signed_roots z hz

theorem compact_five_actual (v : Fin 5→ℝ) (vp : ∀ i,0<v i) (ord : Antitone v)
    (mass : v 2+v 3+v 4=1) (small : v 1≤21) : fiveDirectConstant<rho v 2 :=
  PhysicalConclusion.compact_five_actual signed_roots v vp ord mass small

theorem unrestricted_five_exact :
    C 5 2=fiveDirectConstant ∧
    (∀ v : Fin 5→ℝ,(∀ i,0<v i) → fiveDirectConstant<rho v 2) ∧
    Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (by decide : 3≤5)) t) 2)
      (𝓝[>] (0:ℝ)) (𝓝 fiveDirectConstant) :=
  PhysicalConclusion.unrestricted_five_exact signed_roots

#print axioms unrestricted_five_exact

end VolumePaper.PairEnd.FiveSpectral.Assembled
