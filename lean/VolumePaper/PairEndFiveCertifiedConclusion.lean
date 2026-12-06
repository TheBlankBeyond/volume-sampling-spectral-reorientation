import VolumePaper.PairEndFiveForestGeneric
import VolumePaper.PairEndFiveFrameExact
import VolumePaper.PairEndFiveWeakCertified

namespace VolumePaper.PairEnd.FiveSpectral.PhysicalConclusion
set_option maxRecDepth 30000
set_option maxHeartbeats 0
open VolumePaper.Model Filter
open scoped Topology
structure Roots : Prop where
  root00_00 : OriginalLower fiveDirectConstant (⟨⟨333333333,500000000⟩,⟨0,1000000000⟩,⟨333333333,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩)
  root00_01 : OriginalLower fiveDirectConstant (⟨⟨500000000,666666666⟩,⟨0,1000000000⟩,⟨333333333,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩)
  root01_00 : OriginalLower fiveDirectConstant (⟨⟨1250000000,1500000000⟩,⟨0,1000000000⟩,⟨333333333,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩)
  root02_00 : OriginalLower fiveDirectConstant (⟨⟨1500000000,2000000000⟩,⟨0,1000000000⟩,⟨333333333,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩)
  root03_00 : OriginalLower fiveDirectConstant (⟨⟨666666666,833333333⟩,⟨0,1000000000⟩,⟨333333333,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩)
  root04_00 : OriginalLower fiveDirectConstant (⟨⟨833333333,1000000000⟩,⟨0,1000000000⟩,⟨333333333,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩)
  root05_00 : OriginalLower fiveDirectConstant (⟨⟨1000000000,1125000000⟩,⟨0,1000000000⟩,⟨333333333,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩)
  root06_00 : OriginalLower fiveDirectConstant (⟨⟨1125000000,1250000000⟩,⟨0,1000000000⟩,⟨333333333,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩)
  root07_00 : OriginalLower fiveDirectConstant (⟨⟨2000000000,3000000000⟩,⟨0,1000000000⟩,⟨333333333,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩)
  root08_00 : OriginalLower fiveDirectConstant (⟨⟨3000000000,4000000000⟩,⟨0,1000000000⟩,⟨333333333,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩)
  root09_00 : OriginalLower fiveDirectConstant (⟨⟨4000000000,5000000000⟩,⟨0,1000000000⟩,⟨333333333,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩)
  root10_00 : OriginalLower fiveDirectConstant (⟨⟨5000000000,7000000000⟩,⟨0,1000000000⟩,⟨333333333,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩)
  root11_00 : OriginalLower fiveDirectConstant (⟨⟨7000000000,8000000000⟩,⟨0,1000000000⟩,⟨333333333,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩)
  root11_01 : OriginalLower fiveDirectConstant (⟨⟨8000000000,12000000000⟩,⟨0,1000000000⟩,⟨333333333,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩)
  root12_00 : OriginalLower fiveDirectConstant (⟨⟨12000000000,16000000000⟩,⟨0,1000000000⟩,⟨333333333,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩)
  root12_01 : OriginalLower fiveDirectConstant (⟨⟨16000000000,21000000000⟩,⟨0,1000000000⟩,⟨333333333,1000000000⟩,⟨0,1000000000⟩,⟨0,1000000000⟩⟩)

def cuts : List ℤ := [500000000,666666666,833333333,1000000000,1125000000,1250000000,1500000000,2000000000,3000000000,4000000000,5000000000,7000000000,8000000000,12000000000,16000000000,21000000000]
theorem all_slabs (rs : Roots) (z : ℤ×ℤ) (hz : z∈adjacentSlabs 333333333 cuts) :
    OriginalLower fiveDirectConstant (slab z.1 z.2) := by
  simp only [cuts,adjacentSlabs,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact rs.root00_00
  · exact rs.root00_01
  · exact rs.root03_00
  · exact rs.root04_00
  · exact rs.root05_00
  · exact rs.root06_00
  · exact rs.root01_00
  · exact rs.root02_00
  · exact rs.root07_00
  · exact rs.root08_00
  · exact rs.root09_00
  · exact rs.root10_00
  · exact rs.root11_00
  · exact rs.root11_01
  · exact rs.root12_00
  · exact rs.root12_01

theorem compact_five_actual (rs : Roots) (v : Fin 5→ℝ) (vp : ∀ i,0<v i) (ord : Antitone v)
    (mass : v 2+v 3+v 4=1) (small : v 1≤21) : fiveDirectConstant<rho v 2 := by
  have u : (1:ℝ)/3≤v 1 := by
    linarith only [mass,ord (show (1:Fin 5)≤2 by decide),ord (show (1:Fin 5)≤3 by decide),
      ord (show (1:Fin 5)≤4 by decide)]
  apply global_assembly 333333333 cuts (by decide) (all_slabs rs) v vp ord mass
  · norm_num [S] at ⊢
    linarith only [u]
  · norm_num [S,lastCut,cuts] at ⊢
    linarith only [small]

theorem unrestricted_five_exact (rs : Roots) :
    C 5 2=fiveDirectConstant ∧
    (∀ v : Fin 5→ℝ,(∀ i,0<v i) → fiveDirectConstant<rho v 2) ∧
    Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (by decide : 3≤5)) t) 2)
      (𝓝[>] (0:ℝ)) (𝓝 fiveDirectConstant) :=
  five_direct_exact_of_branches five_planar_frame_exact
    (five_direct_strict_from_domains (compact_five_actual rs) FiveWeak.five_large_heads)

#print axioms unrestricted_five_exact

end VolumePaper.PairEnd.FiveSpectral.PhysicalConclusion
