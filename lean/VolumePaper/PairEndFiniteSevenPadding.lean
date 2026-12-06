import VolumePaper.PairEndFiniteSmallCyclic
import VolumePaper.PairEndFiniteWaterfilledHeads
import VolumePaper.PairEndFiniteNewtonPhysical

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model VolumePaper.Diffuse
noncomputable section

def padSeven {r : ℕ} (w : Fin (r+3)→ℝ) (i : Fin 7) : ℝ := if h : i.val<r+3 then w ⟨i.val,h⟩ else 0

theorem pad_seven_sum {r : ℕ} (small : r≤4) (w : Fin (r+3)→ℝ) (f : ℝ→ℝ) (zero : f 0=0) :
    ∑i,f (padSeven w i)=∑i,f (w i) := by
  let e := Fin.castLEEmb (show r+3≤7 by omega)
  have image (i:Fin 7) : i∈univ.map e ↔ i.val<r+3 := by
    rw [mem_map]
    constructor
    · rintro ⟨j,_,rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i.val,hi⟩,mem_univ _,Fin.ext rfl⟩
  have eq := sum_subset (s₁:=univ.map e) (s₂:=univ) (subset_univ _)
    (f:=fun i=>f (padSeven w i)) (by
      intro i _ h
      change f (if h' : i.val<r+3 then w ⟨i.val,h'⟩ else 0)=0
      rw [dif_neg (fun k => h ((image i).mpr k))]
      exact zero)
  rw [←eq,sum_map]
  apply sum_congr rfl
  intro i _
  change f (if h : i.val<r+3 then w ⟨i.val,h⟩ else 0)=f (w i)
  rw [dif_pos i.isLt]

theorem pad_seven_residue {r : ℕ} (small : r≤4) (w : Fin (r+3)→ℝ) :
    let t := padSeven w
    residualBin w 0=t 1+t 4 ∧ residualBin w 1=t 2+t 5 ∧ residualBin w 2=t 3+t 6 := by
  interval_cases r <;> norm_num [residualBin,padSeven,Fin.sum_univ_succ]
  all_goals first | exact ⟨rfl,rfl,rfl⟩ | exact ⟨rfl,rfl⟩ | rfl

theorem pad_seven_nonneg {r : ℕ} (w : Fin (r+3)→ℝ) (wp : ∀j,0≤w j) (i : Fin 7) :
    0≤padSeven w i := by
  unfold padSeven;split <;> first | exact wp _ | exact le_rfl

theorem pad_seven_order {r : ℕ} (w : Fin (r+3)→ℝ) (wp : ∀j,0≤w j) (wo : Antitone w) :
    Antitone (padSeven w) := by
  intro i j h
  dsimp only [padSeven]
  split <;> split
  · exact wo h
  · rename_i x y;omega
  · exact wp _
  · exact le_rfl

theorem pad_seven_u_v {r : ℕ} (small : r≤4) (w : Fin (r+3)→ℝ) (mass : ∑i,w i=1) :
    let z := padSeven w
    elementary w 2=(1-∑i,(z i)^2)/2 ∧ elementary w 3=(1-3*(∑i,(z i)^2)+2*(∑i,(z i)^3))/6 := by
  have two := esp_two_moment w univ
  have three := third_symmetric_moment w univ
  have sq := pad_seven_sum small w (·^2) (by norm_num)
  have cu := pad_seven_sum small w (·^3) (by norm_num)
  rw [mass,←sq] at two three
  rw [←cu] at three
  change espOn w univ 2=_ ∧ espOn w univ 3=_
  constructor <;> linarith only [two,three]

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
