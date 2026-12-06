import VolumePaper.ExpansionMultilevel
import VolumePaper.UniversalEndpoints

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model VolumePaper.Diffuse
open scoped BigOperators

/-- Unit adjacent-ESP normalization forces at least one unit of tail mass and
bounds the sum of head exclusion weights by the tail mass on the actual spectrum. -/
theorem normalized_mass_bounds {k m : ℕ} (hk : 0<k) (hm : 0<m)
    (v : Fin (k+m) → ℝ) (hv : ∀ i,0<v i)
    (hn : elementary v (k+1)=elementary v k) :
    let S := ∑ j : Fin m, v (j.natAdd k)
    1 ≤ S ∧ (∑ i : Fin k, 1/(1+v (i.castAdd m))) ≤ S := by
  let S := ∑ j : Fin m, v (j.natAdd k)
  have hp := universal_elementary_positive (by omega : k≤k+m) v hv
  have hpad := universal_esp_padding k m 0 v (fun i => (hv i).le)
  have hz (w : Fin m → ℝ) : elementary w 0=1 := by simp [elementary]
  simp only [Nat.add_zero,zero_add,hz,mul_one,universal_elementary_one,hn] at hpad
  have hmass : 1 ≤ S := by
    apply (le_of_mul_le_mul_left (a := elementary v k) ?_ hp)
    simpa [S] using hpad
  have hs := ExpansionMultilevel.normalized_exclusion_sum hk (by omega) v hv hn
  rw [Fin.sum_univ_add] at hs
  have diff (j : Fin m) : 1 - 1/(1+v (j.natAdd k)) ≤ v (j.natAdd k) := by
    let u := v (j.natAdd k)
    change 1 - 1/(1+u) ≤ u
    have hu : 0<u := hv _
    have hd : 0<1+u := by positivity
    apply (le_of_mul_le_mul_right (a := 1+u) ?_ hd)
    rw [sub_mul,div_mul_cancel₀ _ hd.ne']
    nlinarith only [sq_nonneg u]
  have tail := sum_le_sum (s:=univ) (fun j _ => diff j)
  rw [sum_sub_distrib] at tail
  simp only [sum_const, card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at tail
  rw [show k+m-k=m by omega] at hs
  exact ⟨hmass,by linarith⟩

/-- Sum over all coordinates of the weight of k-subsets avoiding that
coordinate. Every such subset contributes once for each omitted label. -/
private theorem avoiding_sum {n k : ℕ} (v : Fin n → ℝ) :
    ∑ i, espOn v (univ.erase i) k = (n-k : ℕ) * elementary v k := by
  classical
  have sets (i : Fin n) : (univ.erase i).powersetCard k =
      (univ.powersetCard k).filter (fun I : Finset (Fin n) => i ∉ I) := by
    ext I
    simp only [mem_powersetCard,mem_filter,subset_univ,true_and]
    exact ⟨fun ⟨h,hc⟩ => ⟨hc,fun hi => notMem_erase i _ (h hi)⟩,
      fun ⟨hc,hi⟩ => ⟨fun j hj => mem_erase.mpr ⟨fun eq => hi (eq ▸ hj),mem_univ _⟩,hc⟩⟩
  simp_rw [espOn,sets,sum_filter]
  rw [sum_comm]
  unfold elementary
  rw [mul_sum]
  apply sum_congr rfl
  intro I hI
  rw [← sum_filter]
  simp [show (univ.filter fun i : Fin n => i ∉ I)=Iᶜ by ext; simp,
    card_compl,(mem_powersetCard.mp hI).2]

private theorem inserted_ratio_cross {n k : ℕ} (v : Fin n → ℝ) (hv : ∀ i,0<v i)
    (s : Finset (Fin n)) (i : Fin n) (hi : i ∉ s) (hk : 0<k) :
    espOn v s (k+1) * espOn v (insert i s) k ≤
    espOn v s k * espOn v (insert i s) (k+1) := by
  classical
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  let l := s.toList
  have ident (d : ℕ) : VolumeGeneral.esp (l.map v) d=espOn v s d := by
    simpa [l] using universal_list_esp_labels v l (nodup_toList _) d
  have pos : ∀ x ∈ l.map v, 0≤x := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact (hv i).le
  have hh := VolumeGeneral.esp_cross (l.map v) pos ((j:ℤ)+1) ((j:ℤ)+1) le_rfl
  rw [add_sub_cancel_right] at hh
  simp only [← Nat.cast_succ,ident] at hh
  rw [esp_insert v hi j,esp_insert v hi (j+1)]
  change espOn v s (j+1+1) * _ ≤ espOn v s (j+1) * _
  nlinarith only [mul_le_mul_of_nonneg_left hh (hv i).le]

/-- Restricting to a prefix (or any set containing at least k coordinates)
preserves the upper bound one for the adjacent ESP quotient. -/
theorem restrict_adjacent_quotient {n k : ℕ} (hk : 0<k) (v : Fin n → ℝ)
    (hv : ∀ i,0<v i) {S T : Finset (Fin n)} (hST : S ⊆ T) (hS : k≤S.card)
    (hT : espOn v T (k+1) ≤ espOn v T k) :
    espOn v S (k+1) ≤ espOn v S k := by
  classical
  generalize hct : T.card=N
  induction N using Nat.strong_induction_on generalizing T with
  | h N ih =>
    by_cases h : S=T
    · simpa only [h] using hT
    obtain ⟨i,hi,hs⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hST,h⟩)
    have hsub : S ⊆ T.erase i :=
      fun j hj => mem_erase.mpr ⟨fun eq => hs (eq ▸ hj),hST hj⟩
    have pos : 0<espOn v T k := sum_pos (fun _ _ => prod_pos (fun j _ => hv j))
      (powersetCard_nonempty.mpr (hS.trans (card_le_card hST)))
    have nonneg : 0≤espOn v (T.erase i) k :=
      sum_nonneg (fun I _ => prod_nonneg (fun j _ => (hv j).le))
    have cross := inserted_ratio_cross v hv (T.erase i) i (notMem_erase _ _) hk
    rw [insert_erase hi] at cross
    have step := le_of_mul_le_mul_right
      (cross.trans (mul_le_mul_of_nonneg_left hT nonneg)) pos
    have hc := card_erase_add_one hi
    exact ih _ (by omega : (T.erase i).card<N) hsub step rfl

/-- Adjacent quotient inequality on a physically indexed spectral prefix. -/
theorem prefix_adjacent_quotient {r n k : ℕ} (hk : 0<k) (hkr : k≤r)
    (f : Fin r ↪ Fin n) (v : Fin n → ℝ) (hv : ∀ i,0<v i)
    (hn : elementary v (k+1) ≤ elementary v k) :
    elementary (v ∘ f) (k+1) ≤ elementary (v ∘ f) k := by
  classical
  have eq (j : ℕ) : espOn v (univ.map f) j = elementary (v ∘ f) j := by
    unfold espOn elementary
    rw [powersetCard_map,sum_map]
    apply sum_congr rfl
    intro I _
    change (∏ i ∈ I.map f, v i) = _
    rw [prod_map]
    rfl
  rw [←eq,←eq]
  exact restrict_adjacent_quotient hk v hv (subset_univ _) (by simpa using hkr) hn

/-- Exact deterministic prefix estimate in (M5). The smallness assumption
is the adjacent ESP inequality on this prefix. The minimum variance u can
be taken to be its last ordered tail eigenvalue. -/
theorem prefix_quantile_count {k t : ℕ} (hk : 0<k) (ht : 0<t)
    (v : Fin (k+t) → ℝ) (u : ℝ) (hu : 0<u) (hmin : ∀ i,u≤v i)
    (hn : elementary v (k+1) ≤ elementary v k) :
    let V := ∑ i : Fin k, 1/(1+v (i.castAdd t))
    (t:ℝ) * elementary v k / elementary v (k+1) ≤ V+(2*V+1)/u := by
  classical
  let Z := elementary v (k+1)
  let D := elementary v k
  let V := ∑ i : Fin k, 1/(1+v (i.castAdd t))
  let W (i : Fin (k+t)) := espOn v (univ.erase i) k
  let W' (i : Fin (k+t)) := espOn v (univ.erase i) (k+1)
  let p (i : Fin (k+t)) := v i * W i / Z
  have hv (i) : 0<v i := hu.trans_le (hmin i)
  have hZ : 0<Z := universal_elementary_positive (by omega) v hv
  have hD : 0<D := universal_elementary_positive (by omega) v hv
  have hw (i) : 0≤W i := sum_nonneg (fun I _ => prod_nonneg (fun j _ => (hv j).le))
  have hw' (i) : 0≤W' i := sum_nonneg (fun I _ => prod_nonneg (fun j _ => (hv j).le))
  have split (i) : Z = W' i + v i * W i := by
    simpa [Z,W,W',espOn,elementary] using esp_insert v (notMem_erase i univ) k
  have hp0 (i) : 0≤p i := div_nonneg (mul_nonneg (hv i).le (hw i)) hZ.le
  have hp1 (i) : p i≤1 := (div_le_one hZ).mpr (by linarith only [split i,hw' i])
  have hplow (i) : 1 - p i ≤ 1/(1+v i) := by
    have hh : W' i*D ≤ W i*Z := by
      simpa [W,W',Z,D,espOn,elementary] using
        inserted_ratio_cross v hv (univ.erase i) i (notMem_erase _ _) hk
    have below : W' i≤W i := le_of_mul_le_mul_right
      (hh.trans (mul_le_mul_of_nonneg_left hn (hw i))) hD
    have hd : 0 < 1+v i := by linarith only [hv i]
    apply (le_div_iff₀ hd).mpr
    apply (le_of_mul_le_mul_right (a := Z) ?_ hZ)
    change (1-v i*W i/Z)*(1+v i)*Z ≤ _
    field_simp [hZ.ne']
    rw [split i]
    nlinarith only [mul_le_mul_of_nonneg_left below (hv i).le]
  have hsumP : (∑ i, p i) = (k:ℝ)+1 := by
    have h := avoiding_sum (k:=k+1) v
    change (∑ i,W' i) = _ at h
    have he i : v i*W i=Z-W' i := by linarith only [split i]
    simp only [p,←sum_div,he,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,h,show k+t-(k+1)=t-1 by omega,Nat.cast_sub (by omega : 1≤t)]
    apply (div_eq_iff hZ.ne').mpr
    change _ = _*elementary v (k+1)
    dsimp only [Z]
    push_cast
    ring
  have hsumInv : (∑ i, p i / v i) = (t:ℝ)*D/Z := by
    have he i : p i/v i=W i/Z := by dsimp [p]; field_simp [(hv i).ne']
    simp only [he,←sum_div,W,avoiding_sum,show k+t-k=t by omega,D]
  have hhead (i : Fin k) : p (i.castAdd t)/v (i.castAdd t) ≤
      (1+1/u)*(1/(1+v (i.castAdd t))) := by
    let x := v (i.castAdd t)
    have hx : 0<x := hv _
    apply (div_le_div_of_nonneg_right (hp1 _) hx.le).trans
    change 1/x ≤ (1+1/u)*(1/(1+x))
    have hd : 0<1+x := by positivity
    field_simp
    nlinarith only [hmin (i.castAdd t)]
  have htail (j : Fin t) : p (j.natAdd k)/v (j.natAdd k) ≤ p (j.natAdd k)/u :=
    div_le_div_of_nonneg_left (hp0 _) hu (hmin _)
  have hdiff := sum_le_sum (s:=univ) (fun (i : Fin k) _ => hplow (i.castAdd t))
  rw [sum_sub_distrib] at hdiff
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hdiff
  rw [Fin.sum_univ_add] at hsumP hsumInv
  have htp : (∑ j : Fin t,p (j.natAdd k)) ≤ 1+V := by dsimp only [V]; linarith
  have A := sum_le_sum (s:=univ) (fun i _ => hhead i)
  have B := sum_le_sum (s:=univ) (fun j _ => htail j)
  rw [←Finset.mul_sum] at A
  rw [←sum_div] at B
  change (t:ℝ)*D/Z ≤ V+(2*V+1)/u
  rw [←hsumInv]
  have h := add_le_add A (B.trans (div_le_div_of_nonneg_right htp hu.le))
  convert h using 1
  dsimp only [V]
  ring

#print axioms normalized_mass_bounds
#print axioms prefix_adjacent_quotient
#print axioms prefix_quantile_count
end VolumePaper.MultiEnd
