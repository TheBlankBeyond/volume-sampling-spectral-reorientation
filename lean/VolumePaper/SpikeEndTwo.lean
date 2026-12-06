import VolumePaper.SpikeEndMean

namespace VolumePaper.SpikeEnd

open Finset Filter VolumePaper.Model
open scoped Topology BigOperators

private theorem elementary_zero_of_pos {r a : ℕ} (ha : 0 < a) :
    elementary (fun _ : Fin r => (0:ℝ)) a = 0 := by
  apply sum_eq_zero
  intro T hT
  have hcard := (mem_powersetCard.mp hT).2
  obtain ⟨i,hi⟩ := card_pos.mp (by rwa [hcard])
  exact prod_eq_zero hi rfl

theorem no_finite_spikes_coefficient {r j : ℕ} (hj : r ≤ j) :
    spikeCoefficient (fun _ : Fin r => 0) j = (((j-r).factorial : ℝ))⁻¹ := by
  unfold spikeCoefficient
  rw [sum_eq_single 0]
  · simp [elementary]
  · intro b _ hb
    rw [elementary_zero_of_pos (Nat.pos_of_ne_zero hb), zero_mul]
  · simp [hj]

/-- Actual volume-sampling mean for the two escaping head eigenvalues.
No condition on their quotient is needed. -/
theorem two_spike_physical_mean {k : ℕ} (hk : 2 ≤ k) (n : ℕ → ℕ)
    (ev : ∀ i, Fin (n i) → ℝ) (e : ∀ i, Fin 2 ↪ Fin (n i))
    (hpos : ∀ i z, 0 < ev i z)
    (S : ℕ → ℝ) (hS : ∀ i, S i = ∑ z ∈ (univ.map (e i))ᶜ, ev i z)
    (hSp : ∀ i, 0 < S i)
    (A : ℕ → ℝ) (ha : Tendsto A atTop (𝓝 0))
    (hbound : ∀ i z, z ∈ (univ.map (e i))ᶜ → ev i z / S i ≤ A i)
    (hd : ∀ j, Tendsto (fun i => S i / ev i (e i j)) atTop (𝓝 0)) :
    Tendsto (fun i => y (ev i) k / S i) atTop (𝓝 (((k:ℝ)+1)/((k:ℝ)-1))) := by
  have E := finite_spike_volume_mean n ev e hpos S hS hSp A ha hbound
    (fun _ => 0) hd (by simpa using hk)
  rw [no_finite_spikes_coefficient (by omega : 2≤k+1),
    no_finite_spikes_coefficient hk] at E
  have h : k+1-2 = (k-2)+1 := by omega
  rw [h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_sub hk] at E
  have hf : ((k-2).factorial : ℝ) ≠ 0 := by positivity
  have hK : (k:ℝ) - 1 ≠ 0 := by
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have target : ((k:ℝ)+1)*(((k:ℝ)-2+1)*((k-2).factorial:ℝ))⁻¹ /
        (((k-2).factorial:ℝ)⁻¹) = ((k:ℝ)+1)/((k:ℝ)-1) := by
    rw [show (k:ℝ)-2+1=(k:ℝ)-1 by ring]
    field_simp [hf,hK]
  have h₂ : ((2:ℕ):ℝ) = 2 := by norm_num
  rw [h₂, target] at E
  exact E

#print axioms no_finite_spikes_coefficient
#print axioms two_spike_physical_mean

end VolumePaper.SpikeEnd
