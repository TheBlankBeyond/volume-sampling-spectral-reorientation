import VolumePaper.FixedEndPairInverseFamily

namespace VolumePaper.FixedEnd.PairLocal
open Finset Filter VolumePaper.Model
open scoped Topology BigOperators
noncomputable section

/-- The manuscript's balanced three-line root b_n. -/
def balancedFrameRoot (n : ℕ) : ℝ :=
  1+PairEnd.occupancyRoot ((doubleCount n:ℝ)/(n:ℝ)) ((singletonCount n:ℝ)/(n:ℝ))

theorem balanced_value_frame (n : ℕ) : balancedInverseValue n=(n:ℝ)*balancedFrameRoot n/(2*((n:ℝ)-1)) := by
  unfold balancedInverseValue balancedFrameRoot
  by_cases h : (n:ℝ)-1=0
  · have eq : (n:ℝ)=1 := by linarith
    simp [eq]
  · field_simp [h] <;> ring

/-- The all-spectrum inverse lower comparison and the physical projector
boundary already force the sharp lower direction for the planar frame. -/
theorem eventual_frame_lower :
    ∀ᶠ n : ℕ in atTop,(n:ℝ)*balancedFrameRoot n≤B n 2 := by
  filter_upwards [eventually_ge_atTop 4,eventual_inverse_infimum_lower] with n hn hl
  have upper := (projector_boundary (n:=n) (k:=n-2) (by omega) (by omega)).2
  rw [show n-(n-2)=2 by omega,Nat.cast_sub (by omega : 2≤n)] at upper
  push_cast at upper
  rw [show (n:ℝ)-2+1=(n:ℝ)-1 by ring] at upper
  rw [balanced_value_frame] at hl
  have hp : (4:ℝ)≤n := by exact_mod_cast hn
  exact (div_le_div_iff_of_pos_right (by linarith : 0<2*((n:ℝ)-1))).mp (hl.trans upper)

/-- Only the upper comparison for competitive physical Parseval frames
is needed to finish both the balanced frame value and every inverse
conclusion of the finite pair theorem, in every sufficiently large dimension. -/
theorem eventual_inverse_exact_of_frame_upper :
    ∀ᶠ n : ℕ in atTop,(∀ U : RMat n 2,Parseval U → (n:ℝ)*balancedFrameRoot n≤basisCost U →
      basisCost U≤(n:ℝ)*balancedFrameRoot n) →
      B n 2=(n:ℝ)*balancedFrameRoot n ∧
      C n (n-2)=(n:ℝ)*balancedFrameRoot n/(2*((n:ℝ)-1)) ∧
      (∀v : Fin n→ℝ,(∀i,0<v i) → (n:ℝ)*balancedFrameRoot n/(2*((n:ℝ)-1))<rho v (n-2)) ∧
      Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (Nat.sub_le n (n-2))) t) (n-2))
        (𝓝[>] (0:ℝ)) (𝓝 ((n:ℝ)*balancedFrameRoot n/(2*((n:ℝ)-1)))) := by
  filter_upwards [eventually_ge_atTop 4,eventual_frame_lower,eventual_inverse_exact_of_frame] with n hn low finish
  intro upper
  have bU : B n 2≤(n:ℝ)*balancedFrameRoot n := by
    unfold B
    apply csSup_le
    · obtain ⟨U,hU⟩ := ProjectorLimit.exists_parseval (show 2≤n by omega)
      exact ⟨basisCost U,U,hU,rfl⟩
    · rintro _ ⟨U,hU,rfl⟩
      rcases le_total (basisCost U) ((n:ℝ)*balancedFrameRoot n) with h|h
      · exact h
      · exact upper U hU h
  have eq := le_antisymm bU low
  refine ⟨eq,?_⟩
  rw [←balanced_value_frame]
  exact finish (by rw [eq,balanced_value_frame])

end
end VolumePaper.FixedEnd.PairLocal

