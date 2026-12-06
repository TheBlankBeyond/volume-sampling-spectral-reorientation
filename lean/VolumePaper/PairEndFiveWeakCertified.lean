import VolumePaper.PairEndFiveWeakEndpoint
import VolumePaper.PairEndFiveWeakTree14

namespace VolumePaper.PairEnd.FiveWeak
open VolumePaper.Model
theorem five_large_heads (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : v 2+v 3+v 4=1) (big : 21≤v 1) : (11+Real.sqrt 17)/18<rho v 2 :=
  endpoint_of_cover (fun x y d => node0 x y d ⟨d.1,d.2.1,d.2.2.2.2.2.2,d.2.2.2.2.2.1⟩) v vp ord mass big
end VolumePaper.PairEnd.FiveWeak
