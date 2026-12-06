import VolumePaper.DiffuseFinite
import VolumePaper.DiffuseAverage

namespace VolumePaper.Diffuse
open Finset Filter VolumePaper.Model
open scoped BigOperators Topology

/-- The diffuse-tail limit allows the ambient dimension, subset size, and
entire positive spectrum to vary. The head eigenvalue has no size constraint. -/
theorem diffuse_limit {ι : Type*} {l : Filter ι} (n k : ι → ℕ)
    (hk : ∀ i, 1≤k i) (hkn : ∀ i, k i<n i+2)
    (ev : (i : ι) → Fin (n i+2) → ℝ) (he : ∀ i j, 0<ev i j)
    (hs : ∀ i, Antitone (ev i))
    (hlimit : Tendsto (fun i => (k i:ℝ)*ev i 1 / (∑ j : Fin (n i+1), ev i j.succ)) l (𝓝 0)) :
    Tendsto (fun i => rho (ev i) (k i)) l (𝓝 1) := by
  have hlo := (tendsto_const_nhds (x := (1:ℝ)) (f := l)).sub hlimit
  rw [sub_zero] at hlo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
  · intro i
    exact (diffuse_finite (hk i) (hkn i) (ev i) (he i) (hs i)).1
  · intro i
    exact (div_le_one (y_pos (hkn i) _ (he i))).mpr (x_le_volume_mean (hkn i) _ (he i))

#print axioms diffuse_finite
#print axioms diffuse_limit
end VolumePaper.Diffuse
