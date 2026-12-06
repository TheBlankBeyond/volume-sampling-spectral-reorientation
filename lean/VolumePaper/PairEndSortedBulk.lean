import VolumePaper.PairEndPatterns

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model Hartley
open scoped BigOperators

def zeroExtend {D : ℕ} (w : Fin D → ℝ) (j : ℕ) := if h : j<D then w ⟨j,h⟩ else 0

theorem zeroExtend_antitone {D : ℕ} {w : Fin D → ℝ} (hw : ∀i,0≤w i) (h : Antitone w) :
    Antitone (zeroExtend w) := by
  intro x y hxy
  dsimp [zeroExtend]
  split <;> split
  · exact h hxy
  · omega
  · exact hw _
  · rfl

theorem diffuseCap_sum (h : ℕ) (v : ℕ → ℝ) :
    diffuseCap h v=(∑j : Fin (2*h),v j)+(v 0-v (2*h)) := by
  unfold diffuseCap
  rw [Fin.sum_univ_succ]
  simp [bulkWeight]

theorem sorted_group_bounds {D h : ℕ} (hD : 0<D) (hK : 3*(2*h)≤D) (β : Fin D → ℝ)
    (hβ : ∀i,0≤β i) (hord : Antitone β) (g : Fin 3) :
    let z := fun i : Fin (2*h) => β (groupOrder hD hK g i)
    let A := ((2*h:ℕ):ℝ)/D*(∑i,β i)
    |(∑i,z i)-A|≤2*β ⟨0,hD⟩ ∧ |diffuseCap h (zeroExtend z)-A|≤3*β ⟨0,hD⟩ := by
  let z := fun i : Fin (2*h) => β (groupOrder hD hK g i)
  let A := ((2*h:ℕ):ℝ)/D*(∑i,β i)
  have Z := zeroExtend_antitone hβ hord
  have HB := group_order_mass hD hK g (zeroExtend β) Z
  have H : |(∑i,z i)-A|≤2*β ⟨0,hD⟩ := by
    simpa [z,A,zeroExtend,hD] using HB
  refine ⟨H,?_⟩
  have h₀ : 0≤zeroExtend z 0 ∧ zeroExtend z 0≤β ⟨0,hD⟩ := by
    dsimp only [zeroExtend]
    split
    · exact ⟨hβ _,hord (by change 0≤_; exact Nat.zero_le _)⟩
    · exact ⟨le_rfl,hβ _⟩
  rw [diffuseCap_sum]
  change |(∑i : Fin (2*h),zeroExtend z i)+(zeroExtend z 0-zeroExtend z (2*h))-A|≤_
  have endz : zeroExtend z (2*h)=0 := by simp [zeroExtend]
  have hz (i : Fin (2*h)) : zeroExtend z i=z i := dif_pos i.isLt
  simp only [endz,sub_zero,hz]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp H).1,h₀.1,hβ ⟨0,hD⟩],
    by linarith only [(abs_le.mp H).2,h₀.2]⟩

end VolumePaper.PairEnd
