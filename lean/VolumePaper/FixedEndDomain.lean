import VolumePaper.FixedEndGame
import Mathlib.LinearAlgebra.Matrix.Rank

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology
noncomputable section

/-- Any finite isotropic law has enough support labels to accommodate all
head signal columns. -/
theorem support_dimension {m r : ℕ} (p : Fin m → ℝ) (W : RMat m r) (hp : Isotropic p W) :
    r≤m := by
  have h := (Matrix.rank_mul_le_right (Wᵀ*diagonal p) W).trans (Matrix.rank_le_card_height W)
  rw [(moment_gram p W).symm.trans hp.moment,rank_one] at h
  simpa using h

/-- A unit-mass tail with vanishing per-eigenvalue ceiling eventually has
at least any prescribed finite number of physical labels. -/
theorem tail_dimension_grows {ι : Type*} {l : Filter ι} (n : ι → ℕ)
    (v : ∀ i, Fin (n i) → ℝ) (T : ∀ i, Finset (Fin (n i)))
    (hm : ∀ i, ∑ j∈T i, v i j=1) (A : ι → ℝ) (ha : Tendsto A l (𝓝 0))
    (hb : ∀ i j, j∈T i → v i j≤A i) :
    Tendsto (fun i => (T i).card) l atTop := by
  apply tendsto_atTop.mpr
  intro m
  have hpos : 0<1/((m:ℝ)+1) := by positivity
  filter_upwards [ha.eventually_lt_const hpos] with i hi
  have s := sum_le_sum (s := T i) (fun j hj => hb i j hj)
  rw [hm i,sum_const,nsmul_eq_mul] at s
  by_contra! h
  have hc : ((T i).card:ℝ)<m := by exact_mod_cast h
  have hA : 0<A i := by
    by_contra! h'
    linarith only [s,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (T i).card) h']
  have mpos : 0<(m:ℝ)+1 := by positivity
  rw [lt_div_iff₀ mpos] at hi
  have hm' := mul_le_mul_of_nonneg_right (show ((T i).card:ℝ)≤(m:ℝ)+1 by linarith) hA.le
  linarith

end
end VolumePaper.FixedEnd
