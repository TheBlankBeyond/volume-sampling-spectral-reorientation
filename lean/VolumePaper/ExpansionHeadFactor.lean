import VolumePaper.ExpansionSpectralMean
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace VolumePaper.ExpansionSpectralMean

open Finset VolumePaper.Diffuse
open VolumePaper.Model
open scoped BigOperators

/-- Factor all head eigenvalues out of a coefficient at the head count plus j.
The summation index counts omitted heads. -/
theorem esp_head_factor {ι : Type*} [DecidableEq ι] (v : ι → ℝ)
    (H T : Finset ι) (hdis : Disjoint H T) (hv : ∀ i ∈ H, v i ≠ 0) (j : ℕ) :
    espOn v (H ∪ T) (H.card+j) =
      (∏ i ∈ H, v i) *
        ∑' a : ℕ, espOn (fun i => (v i)⁻¹) H a * espOn v T (a+j) := by
  classical
  rw [tsum_eq_sum (s := range (H.card+1))]
  · have expand :
        (∏ i ∈ H, v i) * (∑ a ∈ range (H.card+1),
          espOn (fun i => (v i)⁻¹) H a * espOn v T (a+j)) =
        ∑ l ∈ (range (H.card+1)).sigma (fun a =>
          (H.powersetCard a) ×ˢ (T.powersetCard (a+j))),
          ((∏ i ∈ H, v i) * (∏ i ∈ l.2.1, (v i)⁻¹)) * (∏ i ∈ l.2.2, v i) := by
      rw [mul_sum, sum_sigma]
      apply sum_congr rfl
      intro a ha
      unfold espOn
      rw [sum_product]
      rw [show ∀ x y z : ℝ, x*(y*z)=y*(x*z) by intros; ring, sum_mul]
      apply sum_congr rfl
      intro A hA
      rw [mul_sum, mul_sum]
      apply sum_congr rfl
      intro J hJ
      dsimp
      ring
    rw [expand]
    unfold espOn
    symm
    let tag (l : Σ _ : ℕ, Finset ι × Finset ι) : Finset ι := (H \ l.2.1) ∪ l.2.2
    refine sum_bij (fun l _ => tag l) ?_ ?_ ?_ ?_
    · intro l hl
      have ha := mem_sigma.mp hl
      have h := mem_product.mp ha.2
      have hA := mem_powersetCard.mp h.1
      have hJ := mem_powersetCard.mp h.2
      have hd : Disjoint (H \ l.2.1) l.2.2 := Disjoint.mono sdiff_subset hJ.1 hdis
      apply mem_powersetCard.mpr
      refine ⟨union_subset_union sdiff_subset hJ.1, ?_⟩
      unfold tag
      rw [card_union_of_disjoint hd, card_sdiff_of_subset hA.1, hA.2, hJ.2]
      have := card_le_card hA.1
      omega
    · rintro ⟨a,A,J⟩ hl ⟨b,B,K⟩ hr eq
      have lp := mem_product.mp (mem_sigma.mp hl).2
      have rp := mem_product.mp (mem_sigma.mp hr).2
      have hA := mem_powersetCard.mp lp.1
      have hJ := mem_powersetCard.mp lp.2
      have hB := mem_powersetCard.mp rp.1
      have hK := mem_powersetCard.mp rp.2
      have ka : H \ tag ⟨a,A,J⟩ = A := by
        ext i
        have dj : i ∈ J → i ∉ H := fun hi hh => disjoint_left.mp hdis hh (hJ.1 hi)
        unfold tag
        simp only [mem_sdiff, mem_union]
        by_cases ha : i ∈ A
        · have hh := hA.1 ha
          have nj : i ∉ J := fun hj => dj hj hh
          simp [ha, hh, nj]
        · simp [ha]
          tauto
      have kb : H \ tag ⟨b,B,K⟩ = B := by
        ext i
        have dk : i ∈ K → i ∉ H := fun hi hh => disjoint_left.mp hdis hh (hK.1 hi)
        unfold tag
        simp only [mem_sdiff, mem_union]
        by_cases hb : i ∈ B
        · have hh := hB.1 hb
          have nk : i ∉ K := fun hk => dk hk hh
          simp [hb, hh, nk]
        · simp [hb]
          tauto
      have hAB : A=B := ka.symm.trans ((congrArg (fun Z => H \ Z) eq).trans kb)
      have hJK : J=K := by
        ext i
        have he := congrArg (fun Z : Finset ι => i ∈ Z) eq
        have eT : i ∈ T → i ∉ H := fun ht hh => disjoint_left.mp hdis hh ht
        by_cases it : i ∈ T
        · simpa [tag,eT it] using iff_of_eq he
        · constructor
          · intro hj
            exact (it (hJ.1 hj)).elim
          · intro hk
            exact (it (hK.1 hk)).elim
      have hab : a=b := hA.2.symm.trans ((congrArg card hAB).trans hB.2)
      subst b B K
      rfl
    · intro I hI
      have hi := mem_powersetCard.mp hI
      let A := H \ I
      let J := I ∩ T
      have partition : (H \ A) ∪ J = I := by
        ext i
        simp only [A,J,mem_union,mem_sdiff,mem_inter]
        constructor
        · rintro (⟨hh,hd⟩ | ⟨h,_⟩)
          · by_contra h
            exact hd ⟨hh,h⟩
          · exact h
        · intro h
          rcases mem_union.mp (hi.1 h) with hH | hT
          · exact Or.inl ⟨hH, fun hx => hx.2 h⟩
          · exact Or.inr ⟨h,hT⟩
      have hA : A ⊆ H := sdiff_subset
      have hJ : J ⊆ T := inter_subset_right
      have hd : Disjoint (H \ A) J := Disjoint.mono sdiff_subset hJ hdis
      have eq : H.card - A.card + J.card = H.card+j := by
        rw [← card_sdiff_of_subset hA, ← card_union_of_disjoint hd, partition, hi.2]
      have leA := card_le_card hA
      have cJ : J.card = A.card+j := by omega
      refine ⟨⟨A.card,A,J⟩, mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le leA),
        mem_product.mpr ⟨mem_powersetCard.mpr ⟨hA,rfl⟩,
          mem_powersetCard.mpr ⟨hJ,cJ⟩⟩⟩,partition⟩
    · intro l hl
      have h := mem_product.mp (mem_sigma.mp hl).2
      have hA := mem_powersetCard.mp h.1
      have hJ := mem_powersetCard.mp h.2
      have hd : Disjoint (H \ l.2.1) l.2.2 := Disjoint.mono sdiff_subset hJ.1 hdis
      have hvA := prod_ne_zero_iff.mpr (fun i hi => hv i (hA.1 hi))
      unfold tag
      rw [prod_union hd, prod_inv_distrib, ← prod_sdiff hA.1]
      field_simp
  · intro a ha
    have h := powersetCard_eq_empty.mpr (show H.card < a by
      have eq : ¬ a < H.card+1 := fun x => ha (mem_range.mpr x)
      omega)
    simp [espOn,h]

theorem finite_spectral_error {ι : Type*} [DecidableEq ι] (v : ι → ℝ)
    (H T : Finset ι) (hdis : Disjoint H T) (hv : ∀ i, 0 < v i)
    (ht : ∑ i ∈ T, v i = 1) {h : ℝ} (hs : ∑ i ∈ H, (v i)⁻¹ = h)
    (hp : 0 < h) (j : ℕ) (hj : j ≤ 1) :
    let E := espOn v (H ∪ T) (H.card+j) / (∏ i ∈ H, v i)
    0 ≤ 1 - E / series h j ∧
    1 - E / series h j ≤ ((∑ i ∈ H, ((v i)⁻¹)^2)/h + h*(∑ i ∈ T, (v i)^2))/2 := by
  dsimp only
  have hprod : (∏ i ∈ H, v i) ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => (hv i).ne')
  rw [esp_head_factor v H T hdis (fun i _ => (hv i).ne') j, mul_div_cancel_left₀ _ hprod]
  exact head_tail_series_error (fun i => (v i)⁻¹) v H T
    (fun i => inv_nonneg.mpr (hv i).le) (fun i => (hv i).le) ht hs hp j hj

/-- The exact elementary symmetric coefficients of a normalized positive
spectrum, with an arbitrary fixed head of size k. -/
theorem physical_spectral_error {n k : ℕ} (v : Fin n → ℝ)
    (hv : ∀ i, 0 < v i) (H : Finset (Fin n)) (hH : H.card = k) (hk : 1 ≤ k)
    (ht : ∑ i ∈ Hᶜ, v i = 1) (j : ℕ) (hj : j ≤ 1) :
    let h := ∑ i ∈ H, (v i)⁻¹
    let E := elementary v (k+j) / (∏ i ∈ H, v i)
    0 ≤ 1 - E / series h j ∧
    1 - E / series h j ≤
      ((∑ i ∈ H, ((v i)⁻¹)^2)/h+h*(∑ i ∈ Hᶜ, (v i)^2))/2 := by
  have hp : 0 < ∑ i ∈ H, (v i)⁻¹ := by
    apply sum_pos
    · intro i _
      exact inv_pos.mpr (hv i)
    · exact card_pos.mp (by omega)
  have err := finite_spectral_error v H Hᶜ disjoint_compl_right hv ht rfl hp j hj
  simpa only [union_compl, hH, espOn, elementary] using err

#print axioms finite_spectral_error
#print axioms physical_spectral_error

end VolumePaper.ExpansionSpectralMean
