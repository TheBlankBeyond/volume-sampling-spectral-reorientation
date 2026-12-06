import VolumePaper.PairEndThreeAll
import VolumePaper.PairEndPhysicalPairBranches
import VolumePaper.PairEndSuffixPhysical
import VolumePaper.PairEndDirectGlobalRigidity

namespace VolumePaper.PairEnd
open Finset Filter VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Topology
noncomputable section

theorem original_compact_direct_separation {r : ℕ} (v : Fin (2+(r+1))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v)
    (h : v ((Fin.last 1).castAdd (r+1))≤54*S₂ v) :
    7/9+3/2000≤rho v 2 := by
  rw [pair_spectral_tail] at h
  exact pair_physical_compact_transfer _ 54 (by norm_num) (by norm_num)
    (fun w wp wo m b => DirectCover.compact_physical_direct_gap w wp wo m b) v vp ord h

theorem original_unrestricted_pair_strict {r : ℕ} (v : Fin (2+(r+1))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v) :
    7/9<rho v 2 := by
  by_cases h : v ((Fin.last 1).castAdd (r+1))≤54*S₂ v
  · exact (show (7:ℝ)/9<7/9+3/2000 by norm_num).trans_le
      (original_compact_direct_separation v vp ord h)
  · have S0 : 0≤S₂ v := by
      rw [pair_spectral_tail]
      exact sum_nonneg (fun i _ => (vp _).le)
    have bound : 21*(∑j : Fin (r+1),v (j.natAdd 2))≤v ((1:Fin 2).castAdd (r+1)) := by
      have A := (lt_of_not_ge h).le
      change 54*S₂ v≤v ((1:Fin 2).castAdd (r+1)) at A
      rw [←pair_spectral_tail]
      linarith only [A,S0]
    exact pair_physical_large_floor v vp ord bound

theorem original_suffix_pair_floor {r : ℕ} (v : Fin (2+(r+1))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v)
    (h : v ((1:Fin 2).castAdd (r+1))≤14*(∑j : Fin (r+1),v (j.natAdd 2))) :
    39/50≤rho v 2 :=
  pair_physical_compact_transfer _ 14 (by norm_num) (by norm_num)
    (fun w wp wo m b => DirectCover.Suffix.compact_physical_suffix_bound w wp wo m b) v vp ord h

theorem original_direct_pair_rigidity {m : ℕ→ℕ} (v : ∀j,Fin (2+(m j+1))→ℝ)
    (vp : ∀ j i,0<v j i) (ord : ∀ j,Antitone (v j))
    (grow : Tendsto (fun j => (m j:ℝ)+1) atTop atTop) :
    let M := fun j => (m j:ℝ)+1
    let A := fun j => v j ((0:Fin (m j+1)).natAdd 2)/S₂ (v j)
    let b := fun j => v j ((Fin.last 1).castAdd (m j+1))/S₂ (v j)
    (Tendsto (fun j => rho (v j) 2) atTop (𝓝 (7/9)) ↔
      Tendsto b atTop atTop ∧ Tendsto A atTop (𝓝 0)) ∧
    (Tendsto (fun j => M j*(rho (v j) 2-(7/9+2/(9*M j)))) atTop (𝓝 0) ↔
      Tendsto (fun j => b j/M j) atTop atTop ∧ Tendsto (fun j => M j*A j) atTop (𝓝 1)) :=
  direct_global_rigidity_physical_from_compact original_compact_direct_separation v vp ord grow

/-- Corollary 5.6 on arbitrary ordered positive real spectra, with all
three coefficients and the codimension maximum in each clause. -/
theorem physical_three_head_correction {n k : ℕ} (k2 : 2≤k) (kn : k<n)
    (v : Fin n→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) :
    max (7/3) ((n:ℝ)/(n-k:ℕ))/((k:ℝ)+1)≤rho v k ∧
    (3≤k → max (117/50) ((n:ℝ)/(n-k:ℕ))/((k:ℝ)+1)≤rho v k) ∧
    (3≤k → 14*(∑i,if k ≤ i.val then v i else 0)≤v ⟨k-1,by omega⟩ →
      max (5/2) ((n:ℝ)/(n-k:ℕ))/((k:ℝ)+1)≤rho v k) :=
  three_head_from_pair k2 kn v vp ord (fun w wp wo => (original_unrestricted_pair_strict w wp wo).le)
    original_suffix_pair_floor

#print axioms original_unrestricted_pair_strict
#print axioms original_direct_pair_rigidity
#print axioms physical_three_head_correction
end
end VolumePaper.PairEnd
