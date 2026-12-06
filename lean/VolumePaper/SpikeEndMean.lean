import VolumePaper.ExpansionHeadFactor
import VolumePaper.UniversalNumerical

namespace VolumePaper.SpikeEnd
open Finset Filter VolumePaper.Diffuse VolumePaper.Model VolumePaper.ExpansionCollision
open scoped Topology BigOperators

theorem esp_spike_factor {ι : Type*} [DecidableEq ι] (v : ι → ℝ)
    (H T : Finset ι) (hdis : Disjoint H T) (hv : ∀ i ∈ H, v i ≠ 0) (k : ℕ) :
    espOn v (H ∪ T) k =
      (∏ i ∈ H, v i) *
        ∑ a ∈ (range (H.card+1)).filter (fun a => H.card ≤ k+a),
          espOn (fun i => (v i)⁻¹) H a * espOn v T (k+a-H.card) := by
  classical
  have expand :
      (∏ i ∈ H, v i) * (∑ a ∈ (range (H.card+1)).filter (fun a => H.card ≤ k+a),
        espOn (fun i => (v i)⁻¹) H a * espOn v T (k+a-H.card)) =
      ∑ l ∈ ((range (H.card+1)).filter (fun a => H.card ≤ k+a)).sigma (fun a =>
        (H.powersetCard a) ×ˢ (T.powersetCard (k+a-H.card))),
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
    have hk := (mem_filter.mp ha.1).2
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
      constructor
      · intro hi
        rcases mem_union.mp hi with h | h
        · obtain ⟨hh,hd⟩ := mem_sdiff.mp h
          by_contra hni
          exact hd (mem_sdiff.mpr ⟨hh,hni⟩)
        · exact (mem_inter.mp h).1
      · intro h
        rcases mem_union.mp (hi.1 h) with hH | hT
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hH, fun hx => (mem_sdiff.mp hx).2 h⟩)
        · exact mem_union_right _ (mem_inter.mpr ⟨h,hT⟩)
    have hA : A ⊆ H := sdiff_subset
    have hJ : J ⊆ T := inter_subset_right
    have hd : Disjoint (H \ A) J := Disjoint.mono sdiff_subset hJ hdis
    have eq : H.card - A.card + J.card = k := by
      rw [← card_sdiff_of_subset hA, ← card_union_of_disjoint hd, partition, hi.2]
    have leA := card_le_card hA
    have hk : H.card ≤ k+A.card := by omega
    have cJ : J.card = k+A.card-H.card := by omega
    refine ⟨⟨A.card,A,J⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le leA),hk⟩,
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

/-- Fixed-degree limits for a diffuse normalized complement, including
degrees larger than a particular finite complement. -/
theorem diffuse_coefficient_limit {n : ℕ → ℕ} (w : ∀ i, Fin (n i) → ℝ)
    (T : ∀ i, Finset (Fin (n i))) (hw : ∀ i z, 0 ≤ w i z)
    (ht : ∀ i, ∑ z ∈ T i, w i z = 1)
    (A : ℕ → ℝ) (ha : Tendsto A atTop (𝓝 0))
    (hbound : ∀ i z, z ∈ T i → w i z ≤ A i) (j : ℕ) :
    Tendsto (fun i => espOn (w i) (T i) j) atTop (𝓝 ((j.factorial : ℝ)⁻¹)) := by
  have b (i : ℕ) : (∑ z ∈ T i, w i z ^ 2) ≤ A i := by
    calc
      _ ≤ ∑ z ∈ T i, A i * w i z := sum_le_sum fun z hz => by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (hbound i z hz) (hw i z)
      _ = _ := by rw [← mul_sum, ht i, mul_one]
  let c : ℝ := (j : ℝ) * ((j : ℝ)-1)/2
  have hc : 0 ≤ c := by
    cases j with
    | zero => simp [c]
    | succ j => simp only [c, Nat.cast_succ, add_sub_cancel_right]; positivity
  have err : Tendsto (fun i => 1-(j.factorial : ℝ)*espOn (w i) (T i) j)
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun i => c*A i) atTop (𝓝 0) by
        simpa using (tendsto_const_nhds (x := c)).mul ha)
    · exact fun i => (normalized_esp_collision (w i) (hw i) (T i) (ht i) j).1
    · exact fun i => (normalized_esp_collision (w i) (hw i) (T i) (ht i) j).2.trans
        (mul_le_mul_of_nonneg_left (b i) hc)
  have hfac : (j.factorial : ℝ) ≠ 0 := by positivity
  have res := ((tendsto_const_nhds (x := (1 : ℝ))).sub err).div_const (j.factorial : ℝ)
  simpa [hfac, one_div] using res

noncomputable def spikeCoefficient {r : ℕ} (d : Fin r → ℝ) (k : ℕ) : ℝ :=
  ∑ a ∈ (range (r+1)).filter (fun a => r ≤ k+a),
    elementary d a * ((k+a-r).factorial : ℝ)⁻¹

theorem factored_coefficient_limit {r : ℕ} (n : ℕ → ℕ) (v : ∀ i, Fin (n i) → ℝ)
    (e : ∀ i, Fin r ↪ Fin (n i)) (hv : ∀ i z, 0 < v i z)
    (ht : ∀ i, ∑ z ∈ (univ.map (e i))ᶜ, v i z = 1)
    (A : ℕ → ℝ) (ha : Tendsto A atTop (𝓝 0))
    (hbound : ∀ i z, z ∈ (univ.map (e i))ᶜ → v i z ≤ A i)
    (d : Fin r → ℝ) (hd : ∀ j, Tendsto (fun i => (v i (e i j))⁻¹) atTop (𝓝 (d j)))
    (k : ℕ) :
    Tendsto (fun i => elementary (v i) k / (∏ z ∈ univ.map (e i), v i z)) atTop
      (𝓝 (spikeCoefficient d k)) := by
  classical
  let H (i : ℕ) := (univ : Finset (Fin r)).map (e i)
  have hc (i : ℕ) : (H i).card = r := by simp [H]
  have factored (i : ℕ) :
      elementary (v i) k / (∏ z ∈ H i, v i z) =
        ∑ a ∈ (range (r+1)).filter (fun a => r ≤ k+a),
          elementary (fun z => (v i (e i z))⁻¹) a * espOn (v i) (H i)ᶜ (k+a-r) := by
    have he := esp_spike_factor (v i) (H i) (H i)ᶜ disjoint_compl_right
      (fun z _ => (hv i z).ne') k
    rw [union_compl, hc i] at he
    have hp : (∏ z ∈ H i, v i z) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun z _ => (hv i z).ne')
    change espOn (v i) univ k / (∏ z ∈ H i, v i z) = _
    rw [he, mul_div_cancel_left₀ _ hp]
    apply sum_congr rfl
    intro a _
    congr 1
    simp only [H, espOn, elementary, powersetCard_map, sum_map, RelEmbedding.coe_toEmbedding,
      mapEmbedding_apply, prod_map]
  have L (a : ℕ) : Tendsto (fun i => elementary (fun z => (v i (e i z))⁻¹) a)
      atTop (𝓝 (elementary d a)) := by
    unfold elementary
    exact tendsto_finsetSum _ fun I _ => tendsto_finsetProd _ fun z _ => hd z
  refine (tendsto_finsetSum ((range (r+1)).filter (fun a => r ≤ k+a)) (fun a _ =>
    (L a).mul (diffuse_coefficient_limit v (fun i => (H i)ᶜ) (fun i z => (hv i z).le)
      ht A ha hbound (k+a-r)))).congr ?_
  exact fun i => (factored i).symm

theorem spikeCoefficient_positive {r k : ℕ} (d : Fin r → ℝ)
    (hd : ∀ z, 0 ≤ d z) (hnull : (univ.filter fun z => d z = 0).card ≤ k) :
    0 < spikeCoefficient d k := by
  classical
  let P := univ.filter (fun z => d z ≠ 0)
  let a := r-k
  have hP : a ≤ P.card := by
    have hp : P = (univ.filter fun z => d z = 0)ᶜ := by ext; simp [P]
    rw [hp, card_compl, Fintype.card_fin]
    omega
  obtain ⟨T, hs, hT⟩ := exists_subset_card_eq hP
  have hE : 0 < elementary d a := by
    unfold elementary
    have hTa : T ∈ (univ : Finset (Fin r)).powersetCard a :=
      mem_powersetCard.mpr ⟨subset_univ _,hT⟩
    refine (prod_pos (s := T) (fun z hz => (hd z).lt_of_ne
      (mem_filter.mp (hs hz)).2.symm)).trans_le ?_
    exact single_le_sum (f := fun I : Finset (Fin r) => ∏ z ∈ I, d z)
      (fun I _ => prod_nonneg (fun z _ => hd z)) hTa
  unfold spikeCoefficient
  apply (mul_pos hE (inv_pos.mpr (by positivity :
    0 < ((k+a-r).factorial : ℝ)))).trans_le
  apply single_le_sum (f := fun b : ℕ => elementary d b * ((k+b-r).factorial : ℝ)⁻¹)
  · intro b _
    apply mul_nonneg
    · exact sum_nonneg (fun I _ => prod_nonneg (fun z _ => hd z))
    · positivity
  · simp [a]
    omega

/-- Appendix A.1's volume mean, on the original scale. The filtered sum
implements reciprocal factorial zero for negative degrees. -/
theorem finite_spike_volume_mean {r k : ℕ} (n : ℕ → ℕ)
    (ev : ∀ i, Fin (n i) → ℝ) (e : ∀ i, Fin r ↪ Fin (n i))
    (hpos : ∀ i z, 0 < ev i z)
    (S : ℕ → ℝ) (hS : ∀ i, S i = ∑ z ∈ (univ.map (e i))ᶜ, ev i z)
    (hSp : ∀ i, 0 < S i)
    (A : ℕ → ℝ) (ha : Tendsto A atTop (𝓝 0))
    (hbound : ∀ i z, z ∈ (univ.map (e i))ᶜ → ev i z / S i ≤ A i)
    (d : Fin r → ℝ) (hd : ∀ j, Tendsto (fun i => S i / ev i (e i j)) atTop (𝓝 (d j)))
    (hnull : (univ.filter fun z => d z = 0).card ≤ k) :
    Tendsto (fun i => y (ev i) k / S i) atTop
      (𝓝 (((k : ℝ)+1)*spikeCoefficient d (k+1)/spikeCoefficient d k)) := by
  let v (i : ℕ) (z : Fin (n i)) := ev i z / S i
  have hv (i : ℕ) (z : Fin (n i)) : 0 < v i z := div_pos (hpos i z) (hSp i)
  have ht (i : ℕ) : ∑ z ∈ (univ.map (e i))ᶜ, v i z = 1 := by
    simp only [v, ← sum_div, ← hS i, div_self (hSp i).ne']
  have hh (j : Fin r) : Tendsto (fun i => (v i (e i j))⁻¹) atTop (𝓝 (d j)) := by
    simpa [v, inv_div] using hd j
  have hd0 : ∀ z, 0 ≤ d z := fun z => ge_of_tendsto' (hh z) (fun i => inv_nonneg.mpr (hv i _).le)
  have E (j : ℕ) := factored_coefficient_limit n v e hv ht A ha hbound d hh j
  have limit := ((tendsto_const_nhds (x := (k : ℝ)+1)).mul (E (k+1))).div
    (E k) (spikeCoefficient_positive d hd0 hnull).ne'
  apply limit.congr
  intro i
  have hp : (∏ z ∈ univ.map (e i), v i z) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun z _ => (hv i z).ne')
  have esc (j : ℕ) : elementary (v i) j = ((S i)⁻¹)^j * elementary (ev i) j := by
    simpa only [v, div_eq_mul_inv, mul_comm] using universal_elementary_scale (ev i) (S i)⁻¹ j
  change (((k : ℝ)+1) * (elementary (v i) (k+1) /
    (∏ z ∈ univ.map (e i), v i z))) /
    (elementary (v i) k / (∏ z ∈ univ.map (e i), v i z)) = _
  rw [esc, esc]
  by_cases hE : elementary (ev i) k = 0
  · simp [y, hE]
  · have hpow : ((S i)⁻¹ : ℝ)^k ≠ 0 := pow_ne_zero _ (inv_ne_zero (hSp i).ne')
    simp only [y, pow_succ]
    field_simp [hp, hpow, (hSp i).ne', hE]
    <;> ring

#print axioms finite_spike_volume_mean

end VolumePaper.SpikeEnd

