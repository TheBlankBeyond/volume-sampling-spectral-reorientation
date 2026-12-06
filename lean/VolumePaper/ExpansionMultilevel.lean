import VolumePaper.FrameExponent
import VolumePaper.FixedMatchedInfima
import VolumePaper.BoundaryFull
import VolumePaper.UniversalESP

namespace VolumePaper.ExpansionMultilevel

open VolumePaper.Model VolumePaper.Design
open Finset VolumePaper.Diffuse
open scoped BigOperators

private theorem count_avoiding {n k : ℕ} (v : Fin n → ℝ) :
    ∑ i, espOn v (univ.erase i) k = (n-k : ℕ) * elementary v k := by
  classical
  have subsets (i : Fin n) : (univ.erase i).powersetCard k =
      (univ.powersetCard k).filter (fun I : Finset (Fin n) => i ∉ I) := by
    ext I
    simp only [mem_powersetCard, mem_filter, subset_univ, true_and]
    constructor
    · rintro ⟨hs, hc⟩
      exact ⟨hc, fun hi => notMem_erase i _ (hs hi)⟩
    · rintro ⟨hc, hi⟩
      exact ⟨fun j hj => mem_erase.mpr ⟨fun he => hi (he ▸ hj), mem_univ _⟩, hc⟩
  simp_rw [espOn, subsets, sum_filter]
  rw [sum_comm]
  unfold elementary
  rw [mul_sum]
  apply sum_congr rfl
  intro I hI
  have hc : I.card = k := (mem_powersetCard.mp hI).2
  rw [← sum_filter]
  simp [show (univ.filter fun i : Fin n => i ∉ I) = Iᶜ by ext; simp, card_compl, hc]

/-- With the physical ESP quotient normalized to one, the sum of
single-site exclusion estimates over all eigenvalues is at most n-k. -/
theorem normalized_exclusion_sum {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (v : Fin n → ℝ) (hv : ∀ i, 0 < v i)
    (hnorm : elementary v (k+1) = elementary v k) :
    ∑ i, (1 : ℝ)/(1+v i) ≤ (n-k : ℕ) := by
  classical
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let E := elementary v (j+1)
  have hE : 0 < E := universal_elementary_positive (by omega) v hv
  have each (i : Fin n) : (1/(1+v i))*E ≤ espOn v (univ.erase i) (j+1) := by
    let s := (univ : Finset (Fin n)).erase i
    let l := s.toList
    have hs : i ∉ l := by simp [l,s]
    have hnodup : (i::l).Nodup := List.nodup_cons.mpr ⟨hs, Finset.nodup_toList _⟩
    have whole (z : ℕ) : VolumeGeneral.esp ((i::l).map v) z = elementary v z := by
      simpa [l,s,espOn,elementary] using universal_list_esp_labels v (i::l) hnodup z
    have remn (z : ℕ) : VolumeGeneral.esp (l.map v) z = espOn v s z := by
      simpa [l] using universal_list_esp_labels v l (Finset.nodup_toList _) z
    have hpos : ∀ x ∈ l.map v, 0 ≤ x := by
      intro x hx
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
      exact (hv w).le
    have hdel := VolumeGeneral.deletion [v i] (l.map v) (by simpa using (hv i).le)
      hpos (j : ℤ) ((j : ℤ)+1) (by simp)
    change VolumeGeneral.esp ((i::l).map v) ((j : ℤ)+1+1) * _ ≤
      VolumeGeneral.esp ((i::l).map v) ((j : ℤ)+1) * _ at hdel
    simp only [← Nat.cast_succ, whole, remn, hnorm] at hdel
    have hsmall : espOn v s j ≤ espOn v s (j+1) :=
      le_of_mul_le_mul_left hdel hE
    have hsplit : E = espOn v s (j+1) + v i * espOn v s j := by
      simpa [s,E,espOn,elementary] using esp_insert v (notMem_erase i (univ : Finset (Fin n))) j
    rw [one_div, ← div_eq_inv_mul]
    apply (div_le_iff₀ (show 0<1+v i by linarith [hv i])).2
    change E ≤ espOn v s (j+1) * (1+v i)
    nlinarith only [hsplit, mul_le_mul_of_nonneg_left hsmall (hv i).le]
  apply le_of_mul_le_mul_right (a := E) _ hE
  rw [sum_mul, ← count_avoiding v]
  exact sum_le_sum (fun i _ => each i)

private theorem beta_nonnegative (d : ℕ) : 0 ≤ beta d := by
  unfold beta
  apply Real.sSup_nonneg
  rintro _ ⟨m, p, V, _, rfl⟩
  exact VolumePaper.Ridge.basisCost_nonneg V

/-- The deterministic equivalence uses the same rank in both directions. -/
theorem balanced_iff_design :
    (∃ A : ℝ, 0 < A ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀,
      B (d+d) d ≤ A * (d : ℝ) * Real.sqrt d) ↔
    (∃ A : ℝ, 0 < A ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, beta d ≤ A * Real.sqrt d) := by
  constructor
  · rintro ⟨A, hA, d₀, hB⟩
    refine ⟨16*A, by positivity, max 1 d₀, ?_⟩
    intro d hd
    have hd1 := (le_max_left 1 d₀).trans hd
    have hD : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have H := (design_round (by omega : d<d+d)).1
    push_cast at H
    have hsq := Real.sq_sqrt hD.le
    have hsq' := Real.sq_sqrt (show 0 ≤ (d : ℝ)+d by positivity)
    have hs := Real.sqrt_nonneg (d : ℝ)
    have gap : Real.sqrt (d : ℝ)/4 ≤ Real.sqrt ((d : ℝ)+d)-Real.sqrt d := by
      by_contra! hh
      have hh' := mul_pos (show 0<5*Real.sqrt (d : ℝ)/4-Real.sqrt ((d : ℝ)+d) by linarith)
        (show 0<5*Real.sqrt (d : ℝ)/4+Real.sqrt ((d : ℝ)+d) by positivity)
      nlinarith only [hh', hsq, hsq', hD]
    have low := pow_le_pow_left₀ (show 0 ≤ Real.sqrt (d : ℝ)/4 by positivity) gap 2
    have h := mul_le_mul_of_nonneg_right low (beta_nonnegative d)
    have hc := (h.trans H).trans (hB d ((le_max_right _ _).trans hd))
    apply (le_of_mul_le_mul_right (a := (d : ℝ)) ?_ hD)
    rw [div_pow, hsq] at hc
    nlinarith only [hc]
  · rintro ⟨A, hA, d₀, hbeta⟩
    refine ⟨2*A, by positivity, max 1 d₀, ?_⟩
    intro d hd
    have hd1 := (le_max_left 1 d₀).trans hd
    have H := (design_round (by omega : d < d+d)).2
    push_cast at H
    have hb := mul_le_mul_of_nonneg_left (hbeta d ((le_max_right _ _).trans hd))
      (show 0 ≤ (d : ℝ)+d by positivity)
    nlinarith only [H.trans hb]

/-- A finite sufficient comparison for the actual infimum over positive
spectra at both smaller-count conventions. -/
theorem unrestricted_upper_both_sides {d q : ℕ} (hd : 1 ≤ d) (hq : d ≤ q) :
    (d : ℝ) * C (d+q) q ≤ 2 * beta d ∧
    ((d : ℝ)+1) * C (d+q) d ≤ 1+2 * beta d := by
  have hD : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hQ : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hDQ : (d : ℝ) ≤ q := by exact_mod_cast hq
  have hbeta := beta_nonnegative d
  have hB := (design_round (by omega : d < d+q)).2
  push_cast at hB
  have hB' : B (d+q) d ≤ 2 * (q : ℝ) * beta d :=
    hB.trans (mul_le_mul_of_nonneg_right (by linarith) hbeta)
  constructor
  · have h := (projector_boundary (n := d+q) (k := q) (by omega) (by omega)).2
    rw [show d+q-q=d by omega] at h
    have hden : (0 : ℝ) < d*((q : ℝ)+1) := by positivity
    have hprod := (le_div_iff₀ hden).1 h
    apply (le_of_mul_le_mul_right (a := (q : ℝ)+1) ?_ (by positivity))
    nlinarith only [hprod, hB', hbeta]
  · have h := (projector_boundary (n := d+q) (k := d) hd (by omega)).2
    rw [complement_basis_identity (by omega : 0<d) (by omega : d+d ≤ d+q)
      (Fin.castLEEmb (by omega : d≤d+q)), show d+q-d=q by omega] at h
    push_cast at h
    have hden : (0 : ℝ) < q*((d : ℝ)+1) := by positivity
    have hprod := (le_div_iff₀ hden).1 h
    apply (le_of_mul_le_mul_right (a := (q : ℝ)) ?_ hQ)
    nlinarith only [hprod, hB', hD]

/-- Square-root design growth suffices uniformly in the ambient dimension
for the unrestricted spectral infimum, on either side of balance. -/
theorem design_growth_implies_unrestricted
    (h : ∃ A : ℝ, 0 < A ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, beta d ≤ A * Real.sqrt d) :
    ∃ A : ℝ, 0 < A ∧ ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ q ≥ d,
      C (d+q) q ≤ A / Real.sqrt d ∧ C (d+q) d ≤ A / Real.sqrt d := by
  obtain ⟨A, hA, d₀, hbeta⟩ := h
  refine ⟨1+2*A, by positivity, max 1 d₀, ?_⟩
  intro d hd q hq
  have hd1 : 1 ≤ d := (le_max_left _ _).trans hd
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hs1 : 1 ≤ Real.sqrt (d : ℝ) := by
    simpa using Real.sqrt_le_sqrt hD
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ d by linarith)
  have H := unrestricted_upper_both_sides hd1 hq
  have Hbeta := hbeta d ((le_max_right _ _).trans hd)
  have bound (c : ℝ) (hc : (d : ℝ)*c ≤ 1+2*beta d) :
      c ≤ (1+2*A)/Real.sqrt d := by
    apply (le_div_iff₀ hs).2
    apply (le_of_mul_le_mul_right (a := Real.sqrt (d : ℝ)) ?_ hs)
    rw [mul_assoc, ← sq, hsq]
    nlinarith only [hc, Hbeta, hs1]
  constructor
  · exact bound _ (by linarith only [H.1])
  · by_cases hz : 0 ≤ C (d+q) d
    · exact bound _ (by nlinarith only [H.2, hz])
    · exact (le_of_not_ge hz).trans (by positivity)

end VolumePaper.ExpansionMultilevel

#print axioms VolumePaper.ExpansionMultilevel.normalized_exclusion_sum
#print axioms VolumePaper.ExpansionMultilevel.balanced_iff_design
#print axioms VolumePaper.ExpansionMultilevel.unrestricted_upper_both_sides
#print axioms VolumePaper.ExpansionMultilevel.design_growth_implies_unrestricted
