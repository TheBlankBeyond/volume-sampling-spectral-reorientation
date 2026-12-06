import VolumePaper.ProjectorLimit
import VolumePaper.MatchedOrbit

namespace VolumePaper.Model

open Finset Matrix Filter Set
open scoped Topology

private theorem rho_nonneg {n k : ℕ} (ev : Fin n → ℝ) (he : ∀ i, 0 < ev i) :
    0 ≤ rho ev k := by
  unfold rho
  apply div_nonneg
  · unfold x
    apply Real.sSup_nonneg
    rintro r ⟨O, hO, rfl⟩
    apply Real.sInf_nonneg
    rintro z ⟨I, _, rfl⟩
    have hd : (Matrix.diagonal ev).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr (fun i => (he i).le)
    have ho : (orientation ev O).PosSemidef := by
      simpa [orientation, Matrix.conjTranspose, Matrix.transpose] using
        hd.mul_mul_conjTranspose_same O
    exact ((ho.inv.submatrix (fun i : (Iᶜ : Finset (Fin n)) => i.val)).inv).trace_nonneg
  · unfold y
    exact div_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
      prod_nonneg fun i _ => (he i).le)) (sum_nonneg fun _ _ =>
        prod_nonneg fun i _ => (he i).le)

private theorem matched_positive {n d : ℕ} (e : Fin d ↪ Fin n) {t : ℝ} (ht : 0 < t) :
    ∀ i, 0 < matchedSpectrum e t i := by
  intro i
  unfold matchedSpectrum
  apply inv_pos.mpr
  split <;> linarith

/-- Proposition prop:boundary: limit on the prescribed positive two-level
ray and its upper bound on the unrestricted positive spectral infimum. -/
theorem projector_boundary_full {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (e : Fin (n - k) ↪ Fin n) :
    Tendsto (fun t => rho (matchedSpectrum e t) k)
      (𝓝[>] (0 : ℝ)) (𝓝 (B n (n - k) / ((n - k : ℕ) * (k + 1) : ℝ))) ∧
    C n k ≤ B n (n - k) / ((n - k : ℕ) * (k + 1) : ℝ) := by
  classical
  let d := n - k
  have hS : (matchedPositions e).card = n - k := by simp [matchedPositions]
  have hym := matched_mean_limit hkn (matchedPositions e) hS
  have hb : Tendsto (ridgeMaximum n d) (𝓝[>] (0 : ℝ)) (𝓝 (B n d)) := by
    convert ProjectorLimit.ridgeSup_tendsto (n := n) (d := d) (by dsimp [d]; omega) using 2
    unfold ridgeMaximum ProjectorLimit.ridgeSup
    congr 1
    ext r
    simp [ridgeMinimum, ProjectorLimit.ridgeMinimum, ProjectorLimit.costSet,
      ridgeCost, ProjectorLimit.ridgeCost]
  have hx : Tendsto (fun t => x (matchedSpectrum e t) k) (𝓝[>] (0 : ℝ)) (𝓝 (B n d)) := by
    apply hb.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (matched_numerator e (by omega) ht).symm
  have hd : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by dsimp [d]; omega)
  have hlim := hx.div hym (ne_of_gt (mul_pos hd (by positivity)))
  refine ⟨hlim, ?_⟩
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨ev, he, rfl⟩; exact rho_nonneg ev he⟩
  · exact ⟨_, matched_positive e ht, rfl⟩

/-- Canonical indexing of the same prescribed eigenvalue multiset. -/
theorem projector_boundary {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (Nat.sub_le n k)) t) k)
      (𝓝[>] (0 : ℝ)) (𝓝 (B n (n - k) / ((n - k : ℕ) * (k + 1) : ℝ))) ∧
    C n k ≤ B n (n - k) / ((n - k : ℕ) * (k + 1) : ℝ) :=
  projector_boundary_full hk hkn (Fin.castLEEmb (Nat.sub_le n k))

end VolumePaper.Model
