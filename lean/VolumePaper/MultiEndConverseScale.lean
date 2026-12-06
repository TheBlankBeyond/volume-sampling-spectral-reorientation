import VolumePaper.MultiEndLocalizedOrder
import VolumePaper.MultiEndPrefixAll
import VolumePaper.MultiEndFiveClauses

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators

/-- The full deterministic converse on all unnormalized positive spectra,
using only the prefix floor and hard-scale uniform normalized tail mass.
These are the two analytic inputs of the lower-scale theorem. -/
theorem converse_of_qualitative_floor_and_mass {D : ℝ} (hD : 0<D)
    (floor : ∀{n j : ℕ},0<j → j<n → ∀z : Fin n → ℝ,(∀i,0<z i) →
      1/(D*Real.sqrt (min j (n-j):ℕ)) ≤ rho z j)
    (tailMass : ∀A : ℝ,0<A → ∃ M : ℝ,0<M ∧ ∃ d : ℕ,∀ k m : ℕ,d≤min k m →
      ∀w : Fin (k+m) → ℝ,(∀i,0<w i) → Antitone w → elementary w (k+1)=elementary w k →
      Real.sqrt (min k m:ℕ)*rho w k≤A → ∑j : Fin m,w (j.natAdd k)≤M) :
    ∀A : ℝ,0<A → ∃ c C : ℝ,0<c ∧ 0<C ∧ ∃b₀ : ℕ,∀{n k : ℕ},k<n → b₀≤min k (n-k) →
      ∀v : Fin n → ℝ,(∀i,0<v i) → Real.sqrt (min k (n-k):ℕ)*rho v k≤A →
      beta ⌊c*(min k (n-k):ℕ)⌋₊ ≤ C*Real.sqrt (min k (n-k):ℕ) := by
  intro A hA
  obtain ⟨M,hM,d,mBound⟩ := tailMass A hA
  let Q := (2*D)*A*(2*M+1)
  have hQ : 0<Q := by dsimp [Q]; positivity
  obtain ⟨c,C,hc,hC,b₁,localBound⟩ := localized_converse_order A M Q hA hM hQ
  obtain ⟨b₂,large⟩ := exists_nat_gt (((2*D)*A*M)^2+1)
  refine ⟨c,C,hc,hC,max 1 (max d (max b₁ b₂)),?_⟩
  intro n k hkn cut v hv perf
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le hkn.le
  subst n
  rw [Nat.add_sub_cancel_left] at cut perf ⊢
  let b := min k m
  have bp : 0<b := by dsimp [b]; omega
  have hk : 0<k := by dsimp [b] at *; omega
  have hm : 0<m := by dsimp [b] at *; omega
  have sb := Real.sqrt_pos.mpr (show 0<(b:ℝ) by exact_mod_cast bp)
  have s2 := Real.sq_sqrt (Nat.cast_nonneg b)
  have near : (2*D)*A*M≤Real.sqrt b := by
    have lb : b₂≤b := by dsimp [b]; omega
    have lb' : (b₂:ℝ)≤b := by exact_mod_cast lb
    by_contra! no
    have e := pow_lt_pow_left₀ no sb.le (by decide : (2:ℕ)≠0)
    nlinarith only [e,large,lb',s2]
  obtain ⟨w,hw,sorted,norm,ratio⟩ := normalized_sorted_representative hkn v hv
  have wk : Real.sqrt b*rho w k≤A := by rw [ratio]; exact perf
  have mass := mBound k m (by omega) w hw sorted norm wk
  obtain ⟨one,heads⟩ := normalized_mass_bounds hk hm w hw norm
  have epos := universal_elementary_positive (by omega : k≤k+m) w hw
  have denom : y w k=(k+1:ℝ) := by simp [y,norm,epos.ne']
  have budget : x w k≤A*((k:ℝ)+1)/Real.sqrt b := by
    rw [rho,denom,←mul_div_assoc] at wk
    have h := (div_le_iff₀ (by positivity : 0<(k+1:ℝ))).mp wk
    apply (le_div_iff₀ sb).mpr
    linarith only [h]
  exact localBound k m b (by dsimp [b]; omega) rfl w hw sorted one (heads.trans mass)
    (uniform_prefix_quantiles_constant hD hk rfl bp w hw sorted norm hA (heads.trans mass) budget near floor) budget

theorem multilevel_converse_of_floor_and_mass
    (floor : ∀{n j : ℕ},0<j → j<n → ∀z : Fin n → ℝ,(∀i,0<z i) →
      1/(2000*Real.sqrt (min j (n-j):ℕ)) ≤ rho z j)
    (tailMass : ∀A : ℝ,0<A → ∃ M : ℝ,0<M ∧ ∃ d : ℕ,∀ k m : ℕ,d≤min k m →
      ∀w : Fin (k+m) → ℝ,(∀i,0<w i) → Antitone w → elementary w (k+1)=elementary w k →
      Real.sqrt (min k m:ℕ)*rho w k≤A → ∑j : Fin m,w (j.natAdd k)≤M) :
    ∀A : ℝ,0<A → ∃ c C : ℝ,0<c ∧ 0<C ∧ ∃b₀ : ℕ,∀{n k : ℕ},k<n → b₀≤min k (n-k) →
      ∀v : Fin n → ℝ,(∀i,0<v i) → Real.sqrt (min k (n-k):ℕ)*rho v k≤A →
      beta ⌊c*(min k (n-k):ℕ)⌋₊ ≤ C*Real.sqrt (min k (n-k):ℕ) :=
  converse_of_qualitative_floor_and_mass (by norm_num : (0:ℝ)<2000) floor tailMass

#print axioms multilevel_converse_of_floor_and_mass
end VolumePaper.MultiEnd
