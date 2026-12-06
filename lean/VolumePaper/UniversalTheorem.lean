import VolumePaper.UniversalNumerical
import VolumePaper.UniversalPacked

namespace VolumePaper.Model
open Finset
open scoped BigOperators

/-- The harmonic prefix supplies the n/(n-k) part of the numerical bound. -/
theorem universal_codimension_bound {n k : ℕ} (hk : 1≤k) (hkn : k<n)
    (v : Fin n → ℝ) (hv : ∀ i,0<v i) (hmono : Antitone v) :
    ((n:ℝ)/(n-k : ℕ))/(k+1) ≤ rho v k := by
  classical
  obtain ⟨t,rfl⟩ : ∃ t,n=k+1+t := ⟨n-(k+1),by omega⟩
  by_cases ht : t=0
  · subst t
    have hr := universal_codimension_one (n:=k+1+0) (by omega) v hv
    rw [show k+1+0-1=k by omega] at hr
    rw [hr,show k+1+0-k=1 by omega]
    simp [show (k:ℝ)+1≠0 by positivity]
  have hh := universal_numeric_of_packed k t (by omega) v hv hmono (by
    intro f hf hp hu
    simpa only [Nat.cast_add,Nat.cast_one] using universal_packed (t:=t) (by omega) f hf hp hu)
  have hx := hh.trans (universal_harmonic_prefix k t v hv hmono)
  have hy := universal_y_positive (by omega : k<k+1+t) v hv
  rw [rho,le_div_iff₀ hy,show k+1+t-k=t+1 by omega]
  push_cast
  calc
    _ = ((k+1+t : ℝ)/(t+1)) * (elementary v (k+1)/elementary v k) := by
      dsimp [y]
      have h : (k+1:ℝ) ≠ 0 := by positivity
      field_simp [h]
    _ ≤ _ := hx

/-- The universal numerical bound on every positive, decreasing spectrum. -/
theorem universal_ratio_bound {n k : ℕ} (hk : 1≤k) (hkn : k<n)
    (v : Fin n → ℝ) (hv : ∀ i,0<v i) (hmono : Antitone v) :
    max 2 ((n:ℝ)/(n-k : ℕ))/(k+1) ≤ rho v k := by
  rw [←max_div_div_right (by positivity : (0:ℝ)≤k+1)]
  exact max_le (universal_two_bound hk hkn v hv) (universal_codimension_bound hk hkn v hv hmono)

/-- All clauses of the manuscript's universal comparison theorem. The split
n=a+r isolates a leading block and keeps a core of size r=m+s. The split
n=k+1+t expresses the harmonic-prefix comparison, including an empty suffix. -/
theorem universal :
    (∀ {n : ℕ}, 2≤n → ∀ v : Fin n → ℝ, (∀ i,0<v i) →
      rho v 1=1 ∧ rho v (n-1)=1) ∧
    (∀ a r s : ℕ, s<r → ∀ v : Fin (a+r) → ℝ, (∀ i,0<v i) → Antitone v →
      x (fun i : Fin r => v (i.natAdd a)) s ≤ x v (a+s)) ∧
    (∀ a r s : ℕ, s<r → ((s+1 : ℝ)/((a:ℝ)+s+1))*C r s ≤ C (a+r) (a+s)) ∧
    (∀ k t : ℕ, ∀ v : Fin (k+1+t) → ℝ, (∀ i,0<v i) → Antitone v →
      (k+1 : ℝ)/(∑ i : Fin (k+1),(v (i.castAdd t))⁻¹) +
        ∑ j : Fin t,v (j.natAdd (k+1)) ≤ x v k) ∧
    (∀ {n k : ℕ}, 1≤k → k<n → ∀ v : Fin n → ℝ, (∀ i,0<v i) → Antitone v →
      max 2 ((n:ℝ)/(n-k : ℕ))/(k+1) ≤ rho v k) :=
  ⟨fun hn v hv => ⟨universal_singleton hn v hv,universal_codimension_one hn v hv⟩,
    universal_padding,universal_C_padding,universal_harmonic_prefix,fun hk hkn v hv hm =>
    universal_ratio_bound hk hkn v hv hm⟩

#print axioms universal
end VolumePaper.Model
