import VolumePaper.PairEndSmallCountAssembly
import VolumePaper.PairEndThreeTheorem
import VolumePaper.PairEndLargeCountBracket
import VolumePaper.PairEndOriginalFour
import VolumePaper.PairEndFiveExactAssembly
import VolumePaper.FixedEndPairEventualExact

namespace VolumePaper.PairEnd
open Filter VolumePaper.Model VolumePaper.FixedEnd.PairLocal VolumePaper.PairTail
open scoped Topology
noncomputable section

def DirectFinitePairFamilies : Prop :=
  ∀ {n : ℕ}, (45≤n ∨ 3∣n) → 3≤n →
    let d := ((n:ℝ)-4+(n:ℝ)*balancedFrameRoot n)/(3*((n:ℝ)-2))
    C n 2=d ∧ (∀ v : Fin n→ℝ,(∀i,0<v i) → (if n=3 then rho v 2=d else d<rho v 2)) ∧
    Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (Nat.sub_le n 2)) t) 2)
      (𝓝[>] (0:ℝ)) (𝓝 d)

/-- All clauses of the unrestricted direct pair comparison, after
instantiating the still separate exact compact certificates. -/
theorem direct_pair_comparison_assembly (short : SmallCountCompactLower)
    (large : CompactLargeLower) :
    ((∀ n : ℕ,4≤n →
        7/9+2/(9*(roundedTailCount (n-2):ℝ))≤C n 2 ∧
        C n 2≤7/9+2/(9*((n:ℝ)-2))) ∧ C 3 2=1) ∧
    (∀ {m : ℕ→ℕ} (v : ∀j,Fin (2+(m j+1))→ℝ),
      (∀ j i,0<v j i) → (∀ j,Antitone (v j)) →
      Tendsto (fun j => (m j:ℝ)+1) atTop atTop →
      let M := fun j => (m j:ℝ)+1
      let A := fun j => v j ((0:Fin (m j+1)).natAdd 2)/S₂ (v j)
      let b := fun j => v j ((Fin.last 1).castAdd (m j+1))/S₂ (v j)
      (Tendsto (fun j => rho (v j) 2) atTop (𝓝 (7/9)) ↔
        Tendsto b atTop atTop ∧ Tendsto A atTop (𝓝 0)) ∧
      (Tendsto (fun j => M j*(rho (v j) 2-(7/9+2/(9*M j)))) atTop (𝓝 0) ↔
        Tendsto (fun j => b j/M j) atTop atTop ∧ Tendsto (fun j => M j*A j) atTop (𝓝 1))) ∧
    Asymptotics.IsBigO atTop (fun n : ℕ=>C n 2-(7/9+2/(9*((n:ℝ)-2))))
      (fun n : ℕ=>((n:ℝ)-2)⁻¹^2) :=
  ⟨finite_direct_comparison_assemble short large,
    fun v vp ord grow=>original_direct_pair_rigidity v vp ord grow,physical_direct_second_order_infimum⟩

theorem direct_finite_pair_family_assembly (short : SmallCountCompactLower)
    (large : CompactLargeLower) : DirectFinitePairFamilies := by
  intro n h hn
  rcases eq_or_lt_of_le hn with h3|h3
  · subst n
    rw [balanced_divisible_direct_value (by decide) (by decide)]
    norm_num only [Nat.cast_ofNat]
    simp only [if_true]
    refine ⟨dimension_three.1,fun v vp=>dimension_three.2 v vp,?_⟩
    exact three_direct_matched
  · dsimp only
    simp only [if_neg h3.ne']
    exact finite_direct_exact_assemble short large (by omega) h

def InverseFinitePairFamilies : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let d := (n:ℝ)*balancedFrameRoot n/(2*((n:ℝ)-1))
    C n (n-2)=d ∧
    (∀ v : Fin n→ℝ,(∀i,0<v i) → d<rho v (n-2)) ∧
    Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (Nat.sub_le n (n-2))) t) (n-2))
      (𝓝[>] (0:ℝ)) (𝓝 d)

theorem inverse_finite_pair_family : InverseFinitePairFamilies :=
  eventual_balanced_inverse_exact.mono (fun _ t=>t.2)

theorem exact_finite_pair_family_assembly (short : SmallCountCompactLower)
    (large : CompactLargeLower) (five : C 5 2=fiveDirectConstant)
    (strict : ∀ v : Fin 5→ℝ,(∀i,0<v i) → fiveDirectConstant<rho v 2) :
    DirectFinitePairFamilies ∧ InverseFinitePairFamilies ∧
    C 4 2=(3+Real.sqrt 5)/6 ∧ C 5 2=fiveDirectConstant ∧
    (∀ v : Fin 5→ℝ,(∀i,0<v i) → fiveDirectConstant<rho v 2) :=
  ⟨direct_finite_pair_family_assembly short large,inverse_finite_pair_family,
    unrestricted_four_sharp,five,strict⟩

#print axioms exact_finite_pair_family_assembly
#print axioms direct_pair_comparison_assembly
end
end VolumePaper.PairEnd
