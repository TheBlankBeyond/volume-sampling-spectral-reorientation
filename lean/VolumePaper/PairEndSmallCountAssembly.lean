import VolumePaper.PairEndFiniteEndpointPhysical
import VolumePaper.PairEndDirectComparisonAssembly

namespace VolumePaper.PairEnd
open Finset Filter VolumePaper.Model VolumePaper.FixedEnd VolumePaper.FixedEnd.PairLocal
open scoped BigOperators Topology
noncomputable section

def smallCountHeadCutoff (m : ℕ) : ℝ :=
  if m=3 ∨ m=4 ∨ m=7 then 42 else 21

def SmallCountCompactLower : Prop :=
  ∀ {m : ℕ},m+3≤21 → ∀ v : Fin (2+(m+3))→ℝ,(∀i,0<v i) → Antitone v →
    (∑j : Fin (m+3),v (j.natAdd 2))=1 →
    v ((1:Fin 2).castAdd (m+3))≤smallCountHeadCutoff (m+3) →
    7/9+2/(9*(roundedTailCount (m+3):ℝ))<rho v 2

theorem smallCount_original_strict (compact : SmallCountCompactLower)
    {n : ℕ} (lo : 5≤n) (hi : n≤23)
    (v : Fin n→ℝ) (vp : ∀i,0<v i) :
    7/9+2/(9*(roundedTailCount (n-2):ℝ))<rho v 2 := by
  obtain ⟨m,rfl⟩ : ∃ m,n=2+(m+3) := ⟨n-5,by omega⟩
  have cnt : 2+(m+3)-2=m+3 := by omega
  rw [cnt]
  let σ := Tuple.sort (fun i => -v i)
  let w := fun i => v (σ i)
  have ord : Antitone w := fun i j h => neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -v i) h)
  have wpos (i : Fin (2+(m+3))) : 0<w i := vp _
  let S := ∑j : Fin (m+3),w (j.natAdd 2)
  have sp : 0<S := sum_pos (fun j _ => wpos _) univ_nonempty
  let z := fun i => w i/S
  have zp i : 0<z i := div_pos (wpos i) sp
  have zo : Antitone z := fun i j h => div_le_div_of_nonneg_right (ord h) sp.le
  have mass : ∑j : Fin (m+3),z (j.natAdd 2)=1 := by
    change (∑j : Fin (m+3),w (j.natAdd 2)/S)=1
    rw [←sum_div]
    exact div_self sp.ne'
  have re : rho z 2=rho v 2 := by
    rw [←rho_permute v σ 2]
    simpa only [z,w,div_eq_inv_mul] using physical_rho_scale (by omega : 2≤2+(m+3)) w wpos S⁻¹ (inv_pos.mpr sp)
  rw [←re]
  rcases le_total (z ((1:Fin 2).castAdd (m+3))) (smallCountHeadCutoff (m+3)) with b|b
  · exact compact (by omega) z zp zo mass b
  · exact FiniteEndpoint.finite_tail_endpoint z zp zo mass (by omega) b

theorem rounded_divisible_tail {n : ℕ} (hd : 3∣n) (h : 3≤n) :
    roundedTailCount (n-2)=n-2 := by
  obtain ⟨p,rfl⟩ := hd
  unfold roundedTailCount
  omega

theorem three_direct_matched :
    Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (by decide : 1≤3)) t) 2)
      (𝓝[>] (0:ℝ)) (𝓝 1) := by
  apply (tendsto_const_nhds (x:=(1:ℝ))).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have pos : 0<t := ht
  symm
  apply dimension_three.2
  intro i
  unfold matchedSpectrum
  split <;> positivity

theorem balanced_divisible_direct_value {n : ℕ} (h : 3≤n) (hd : 3∣n) :
    ((n:ℝ)-4+(n:ℝ)*balancedFrameRoot n)/(3*((n:ℝ)-2))=
      7/9+2/(9*((n:ℝ)-2)) := by
  obtain ⟨r,rfl⟩ : ∃r,n=r+3 := ⟨n-3,by omega⟩
  rw [←prefix_flat_balanced_value]
  have zero : r%3=0 := by omega
  have c : (r:ℝ)=3*(r/3:ℕ) := by exact_mod_cast (show r=3*(r/3) by omega)
  have den : (r:ℝ)+1≠0 := by positivity
  simp only [normalizedPrefix,zero,if_true,Nat.cast_add,Nat.cast_ofNat]
  rw [show (r:ℝ)+3-2=(r:ℝ)+1 by ring,
    show 3*((r/3:ℕ)+1:ℝ)-2=(r:ℝ)+1 by linarith only [c]]
  field_simp [den]
  linarith only [c]

theorem finite_divisible_from_sharp_floor {n : ℕ} (h : 4≤n) (hd : 3∣n)
    (strict : ∀ v : Fin n→ℝ,(∀i,0<v i) → 7/9+2/(9*(roundedTailCount (n-2):ℝ))<rho v 2) :
    let d := ((n:ℝ)-4+(n:ℝ)*balancedFrameRoot n)/(3*((n:ℝ)-2))
    C n 2=d ∧ (∀ v : Fin n→ℝ,(∀i,0<v i) → d<rho v 2) ∧
    Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (Nat.sub_le n 2)) t) 2)
      (𝓝[>] (0:ℝ)) (𝓝 d) := by
  dsimp only
  rw [balanced_divisible_direct_value (by omega) hd]
  have ve (v : Fin n→ℝ) (vp : ∀i,0<v i) :
      7/9+2/(9*((n:ℝ)-2))<rho v 2 := by
    have p := strict v vp
    rwa [rounded_divisible_tail hd (by omega),Nat.cast_sub (by omega : 2≤n)] at p
  exact ⟨le_antisymm (finite_upper h).1 (physical_C_lower_of_ordered (by omega) _
    (fun v vp _ => (ve v vp).le)),ve,(divisible_matched_limits h hd).1⟩

/-- Full finite bracket once the remaining bounded intervals and
the certified large-tail onset are instantiated. -/
theorem finite_direct_comparison_assemble
    (short : SmallCountCompactLower) (large : CompactLargeLower) :
    (∀ n : ℕ,4≤n →
      7/9+2/(9*(roundedTailCount (n-2):ℝ))≤C n 2 ∧
      C n 2≤7/9+2/(9*((n:ℝ)-2))) ∧ C 3 2=1 := by
  apply unrestricted_direct_bracket_of_bounded_counts
  intro n hn _
  by_cases h : 24≤n
  · exact largeCount_rounded_bracket large h
  · exact physical_C_lower_of_ordered (by omega) _
      (fun v vp _ => (smallCount_original_strict short hn (by omega) v vp).le)

/-- Finite ranges for the selected pair, apart from the explicit n=3
exception, from the same remaining compact assumptions as the bracket. -/
theorem finite_direct_exact_assemble (short : SmallCountCompactLower) (large : CompactLargeLower)
    {n : ℕ} (four : 4≤n) (admissible : 45≤n ∨ 3∣n) :
    let d := ((n:ℝ)-4+(n:ℝ)*balancedFrameRoot n)/(3*((n:ℝ)-2))
    C n 2=d ∧ (∀ v : Fin n→ℝ,(∀i,0<v i) → d<rho v 2) ∧
    Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (Nat.sub_le n 2)) t) 2)
      (𝓝[>] (0:ℝ)) (𝓝 d) := by
  rcases admissible with h|three
  · exact conditional_fortyfive_exact large h
  apply finite_divisible_from_sharp_floor four three
  intro v vp
  by_cases small : n≤23
  · have n5 : 5≤n := by omega
    exact smallCount_original_strict short n5 small v vp
  · have low := largeCount_physical_exact_lower large (by omega : 24≤n) v vp
    rw [balanced_divisible_direct_value (by omega) three] at low
    rw [rounded_divisible_tail three (by omega),Nat.cast_sub (by omega : 2≤n)]
    exact low

#print axioms smallCount_original_strict
#print axioms finite_divisible_from_sharp_floor
#print axioms finite_direct_comparison_assemble
#print axioms finite_direct_exact_assemble
end
end VolumePaper.PairEnd
