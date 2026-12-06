import VolumePaper.PairEndSixCover
import VolumePaper.PairEndSmallCountAssembly

namespace VolumePaper.PairEnd.SixExplicitCore
open VolumePaper.Model DirectCover DirectCover.FiniteCompact
noncomputable section

def slab (lo hi : ℤ) : FiveBox := ⟨⟨lo,hi,0,S,0,S,0,S⟩,0,S⟩

def cuts : List ℤ :=
  [250000000,500000000,1000000000,2000000000,4000000000,8000000000,
    12000000000,16000000000,21000000000,42000000000]

theorem actual_six_forest (decks : ℕ→Matrix (Fin 3) (Fin 3) ℤ)
    (five : ∀ w : Fin 5→ℝ,(∀i,0<w i) → fiveDirectConstant<rho w 2)
    (covered : ∀ z∈FiveSpectral.adjacentSlabs 100000000 cuts,∃ T : CoverTree,
      checkSix decks (slab z.1 z.2) T=true)
    (v : Fin 6→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : v 2+v 3+v 4+v 5=1)
    (head : v 1≤42) : (5:ℝ)/6<rho v 2 := by
  have lb : (1:ℝ)/4≤v 1 := by
    linarith only [mass,ord (show (1:Fin 6)≤2 by decide),ord (show (1:Fin 6)≤3 by decide),
      ord (show (1:Fin 6)≤4 by decide),ord (show (1:Fin 6)≤5 by decide)]
  obtain ⟨z,Hz,l,r⟩ := FiveSpectral.cover_adjacent_slabs 100000000 cuts
    ((S:ℝ)*v 1) (by norm_num [S];linarith only [lb])
    (by norm_num [FiveSpectral.lastCut,cuts,S];linarith only [head]) (by decide)
  obtain ⟨T,checked⟩ := covered z Hz
  apply checkSix_sound decks _ T checked five v vp ord mass
  · simp only [cuts,FiveSpectral.adjacentSlabs,List.mem_cons,List.not_mem_nil,or_false] at Hz
    rcases Hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold boxDomain <;> decide
  · have hp : 0≤v 1/v 0 := div_nonneg (vp 1).le (vp 0).le
    have hu : v 1/v 0≤1 := (div_le_one (vp 0)).mpr (ord (by decide : (0:Fin 6)≤1))
    have a : v 2≤1 := by linarith only [mass,vp 3,vp 4,vp 5]
    have j : v 3≤1 := by linarith only [mass,vp 2,vp 4,vp 5]
    have f : v 4≤1 := by linarith only [mass,vp 2,vp 3,vp 5]
    have pos (u : ℝ) (u0 : 0≤u) (u1 : u≤1) : encl 0 S u := by
      unfold encl
      norm_num [S] at *
      constructor <;> linarith only [u0,u1]
    exact ⟨⟨⟨l,r⟩,pos _ hp hu,pos _ (vp 2).le a,pos _ (vp 3).le j⟩,pos _ (vp 4).le f⟩

#print axioms actual_six_forest
end
end VolumePaper.PairEnd.SixExplicitCore
