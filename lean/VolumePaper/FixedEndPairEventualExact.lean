import VolumePaper.FixedEndPairPlanarAsymptotic
import VolumePaper.FixedEndPairInverseFrameBridge

namespace VolumePaper.FixedEnd.PairLocal
open Filter VolumePaper.Model
open scoped Topology
noncomputable section

/-- The finite omission clause of Theorem 5.4, including strictness on
every positive spectrum and convergence of the actual matched ray. -/
theorem eventual_balanced_inverse_exact :
    ∀ᶠ n : ℕ in atTop,
      B n 2=(n:ℝ)*balancedFrameRoot n ∧
      C n (n-2)=(n:ℝ)*balancedFrameRoot n/(2*((n:ℝ)-1)) ∧
      (∀v : Fin n→ℝ,(∀i,0<v i) → (n:ℝ)*balancedFrameRoot n/(2*((n:ℝ)-1))<rho v (n-2)) ∧
      Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (Nat.sub_le n (n-2))) t) (n-2))
        (𝓝[>] (0:ℝ)) (𝓝 ((n:ℝ)*balancedFrameRoot n/(2*((n:ℝ)-1)))) := by
  filter_upwards [eventual_physical_balanced_frame_upper,eventual_inverse_exact_of_frame_upper]
    with n upper finish
  apply finish
  intro U hU _
  exact (le_csSup (ProjectorLimit.basisCost_bddAbove n 2) ⟨U,hU,rfl⟩).trans upper

end
end VolumePaper.FixedEnd.PairLocal
