import VolumePaper.PairEndFiniteEndpointBounds
import VolumePaper.PairEndFinitePhysicalSaving

namespace VolumePaper.PairEnd.FiniteEndpoint
open Finset VolumePaper.Model VolumePaper.Diffuse
noncomputable section

theorem leaf_moment {m : ℕ} (hm : 3≤m) {B : Box} {Rad k : ℚ}
    (ok : pass m Rad B k=true) {A J u : ℝ} (box : inside B A J) (rem : 0≤1-A-J)
    (small : u≤finiteU ((m:ℝ)-2) A J) (uniform : u≤((m:ℝ)-1)/(2*m)) :
    u≤(bounds m B k).u ∧ ((bounds m B k).u:ℝ)<1/2 := by
  have rp := of_decide_eq_true ok
  have a0 : (0:ℝ)≤B.a0 := by exact_mod_cast rp.1
  have j0 : (0:ℝ)≤B.j0 := by exact_mod_cast rp.2.1
  have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
  have mp' : (0:ℝ)<(m:ℝ)-2 := by
    have l : (3:ℝ)≤m := by exact_mod_cast hm
    linarith only [l]
  have ar : (B.a0:ℝ)^2≤A^2 := pow_le_pow_left₀ a0 box.1 2
  have jr : (B.j0:ℝ)^2≤J^2 := pow_le_pow_left₀ j0 box.2.2.1 2
  let lower := max 0 (1-(B.a1:ℝ)-B.j1)
  have lr : lower≤1-A-J := max_le rem (by linarith only [box.2.1,box.2.2.2])
  have sr := div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_left _ _) lr 2) mp'.le
  let q := (B.a0:ℝ)^2+(B.j0:ℝ)^2+lower^2/((m:ℝ)-2)
  have lo : min 1 q≤A^2+J^2+(1-A-J)^2/((m:ℝ)-2) :=
    (min_le_right _ _).trans (by dsimp only [q];linarith only [ar,jr,sr])
  have eq : ((bounds m B k).u:ℝ)=min ((1-min 1 q)/2) (((m:ℝ)-1)/(2*m)) := by
    dsimp only [q,lower,bounds]
    push_cast
    rfl
  rw [eq]
  refine ⟨le_min ?_ uniform,(min_le_right _ _).trans_lt ?_⟩
  · dsimp only [finiteU] at small
    linarith only [small,lo]
  · apply (div_lt_iff₀ (show 0<2*(m:ℝ) by positivity)).mpr
    linarith

end
end VolumePaper.PairEnd.FiniteEndpoint

