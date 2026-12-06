import VolumePaper.PairEndFiveFrameExteriorData
import VolumePaper.PairEndFiveExactAssembly

namespace VolumePaper.PairEnd
open Filter VolumePaper.Model
open scoped Topology

/-- The full five-row planar optimum, with the checked dyadic exterior
and all twelve algebraically certified local faces. -/
theorem five_planar_frame_exact : B 5 2=(9+Real.sqrt 17)/2 :=
  five_frame_exact_of_tree _ FiveFrameExterior.exactExteriorTree_checked

/-- The matched positive spectra limit for the original problem. -/
theorem five_direct_boundary :
    Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (by decide : 3≤5)) t) 2)
      (𝓝[>] (0:ℝ)) (𝓝 fiveDirectConstant) ∧ C 5 2≤fiveDirectConstant :=
  five_direct_boundary_of_frame five_planar_frame_exact

#print axioms five_planar_frame_exact
#print axioms five_direct_boundary
end VolumePaper.PairEnd
