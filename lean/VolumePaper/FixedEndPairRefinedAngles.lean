import VolumePaper.FixedEndPairGroupPartition
import VolumePaper.FixedEndPairGroupArcs
import VolumePaper.FixedEndPairClusterRows

namespace VolumePaper.FixedEnd.PairLocal
open Real Finset
open scoped Real BigOperators
noncomputable section

def refinedAperture : ℝ := arccos (-(137/200))
def refinedExcess : ℝ := refinedAperture-2*π/3
def cycleTurn (g : Fin 3) : ℝ := if g=2 then 2*π else 0
theorem cycleTurn_sum (g : Fin 3) : cycleTurn g+cycleTurn (g+1)+cycleTurn (g+2)=2*π := by
  fin_cases g
  · change 0+0+2*π=2*π; ring
  · change 0+2*π+0=2*π; ring
  · change 2*π+0+0=2*π; ring
theorem cos_cycleTurn (g : Fin 3) (x : ℝ) : cos (x+cycleTurn g)=cos x := by
  dsimp [cycleTurn]; split_ifs <;> simp
theorem sin_cycleTurn (g : Fin 3) (x : ℝ) : sin (x+cycleTurn g)=sin x := by
  dsimp [cycleTurn]; split_ifs <;> simp

theorem refined_cos : cos refinedAperture=-(137/200) := Real.cos_arccos (by norm_num) (by norm_num)
theorem refined_excess_range : 0<refinedExcess ∧ 8*refinedExcess<2*π/3 ∧ 6*refinedExcess≤2 := by
  have t0 : 0≤refinedAperture := Real.arccos_nonneg _
  have tπ : refinedAperture≤π := Real.arccos_le_pi _
  have c₀ : cos (2*π/3)= -(1/2) := by rw [show 2*π/3=π-π/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
  have c₁ : cos (3*π/4)= -(Real.sqrt 2/2) := by rw [show 3*π/4=π-π/4 by ring,Real.cos_pi_sub,Real.cos_pi_div_four]
  have tlo : 2*π/3<refinedAperture := by
    by_contra! h
    have bad := Real.cos_le_cos_of_nonneg_of_le_pi t0 (show 2*π/3≤π by linarith only [Real.pi_pos]) h
    rw [c₀,refined_cos] at bad
    norm_num at bad
  have thi : refinedAperture<3*π/4 := by
    by_contra! h
    have bad := Real.cos_le_cos_of_nonneg_of_le_pi (show 0≤3*π/4 by positivity) tπ h
    rw [c₁,refined_cos] at bad
    have root : 7/5≤Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
    linarith only [bad,root]
  dsimp [refinedExcess]
  exact ⟨by linarith only [tlo],by linarith only [thi],by linarith only [thi,Real.pi_le_four]⟩

theorem refined_arc_margins {u : ℝ} (lo : 2*π-2*refinedAperture≤u) (hi : u≤refinedAperture) :
    728/1000≤sin u ∧ 106/100≤1-cos u := by
  have T0 : 0≤refinedAperture := Real.arccos_nonneg _
  have Tp : refinedAperture≤π := Real.arccos_le_pi _
  have s0 : 0≤sin refinedAperture := Real.sin_nonneg_of_nonneg_of_le_pi T0 Tp
  have sq := Real.sin_sq_add_cos_sq refinedAperture
  rw [refined_cos] at sq
  have s : 728/1000≤sin refinedAperture := by nlinarith only [s0,sq]
  have loS : 728/1000≤sin (2*π-2*refinedAperture) := by
    rw [Real.sin_two_pi_sub,Real.sin_two_mul,refined_cos]
    linarith only [s]
  have c := cosine_gap_floor (show 0≤2*π-2*refinedAperture by linarith only [Tp]) Tp lo hi
  rw [Real.cos_two_pi_sub,Real.cos_two_mul,refined_cos] at c
  exact ⟨sine_arc_floor (by linarith only [Tp]) Tp lo hi loS s,by linarith only [c]⟩

namespace ClusterRows
variable {n : ℕ} (C : ClusterRows n)
def turnGap (g : Fin 3) (i j : Fin n) := C.θ j+cycleTurn g-C.θ i

/-- The three directed arcs in every original transversal triangle total
a full turn. Thus each directed gap is at least 2π−2T as soon as all
three are at most T, independent of the current group radius. -/
theorem exact_gap_lower (T : ℝ)
    (upper : ∀g : Fin 3,∀i : C.Row g,∀j : C.Row (g+1),C.turnGap g i j≤T)
    (g : Fin 3) (i : C.Row g) (j : C.Row (g+1)) : 2*π-2*T≤C.turnGap g i j := by
  let h := g+1
  let l := g+2
  let k : C.Row l := ⟨C.anchor l,C.anchor_label l⟩
  have hl : h+1=l := by dsimp [h,l]; omega
  have lg : l+1=g := by dsimp [l]; fin_cases g <;> decide
  let k' : C.Row (h+1) := ⟨k,k.property.trans hl.symm⟩
  let i' : C.Row (l+1) := ⟨i,i.property.trans lg.symm⟩
  have b := upper h j k'
  have c := upper l k i'
  change C.θ k+cycleTurn (g+1)-C.θ j≤T at b
  change C.θ i+cycleTurn (g+2)-C.θ k≤T at c
  dsimp [turnGap]
  linarith only [b,c,cycleTurn_sum g]
end ClusterRows
end
end VolumePaper.FixedEnd.PairLocal

