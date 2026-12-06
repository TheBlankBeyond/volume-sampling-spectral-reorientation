import VolumePaper.FixedEndSortedPiles
import VolumePaper.FixedEndProtectiveOrbit

namespace VolumePaper.FixedEnd
open Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

theorem mem_initial_heads {s n : ℕ} (h : s≤n) (j : Fin n) :
    j∈matchedPositions (Fin.castLEEmb h) ↔ j.val<s := by
  constructor
  · intro hj
    obtain ⟨i,_,hi⟩ := mem_map.mp hj
    rw [←hi]
    exact i.isLt
  · intro hj
    exact mem_map.mpr ⟨⟨j.val,hj⟩,mem_univ _,Fin.ext rfl⟩

/-- Exact prescribed spectrum with the first r head slots in the first m
signals. The maximum absolute load error includes the m-r signal-axis
dust eigenvalues removed from the contrast budget. -/
theorem pack_initial_spectrum_refined {n m r : ℕ} (hrm : r≤m) (hm : m≤n)
    (v : Fin n → ℝ) (hv : ∀ i, 0<v i) (hs : Antitone v)
    (p : Fin m → ℝ) (hp : ∀ i, 0≤p i) (hpm : ∑ i,p i=1)
    (A : ℝ) (hA : 0≤A)
    (cap : ∀ j, j∈(matchedPositions (Fin.castLEEmb (hrm.trans hm)))ᶜ → v j≤A)
    (mass : ∑ j∈(matchedPositions (Fin.castLEEmb (hrm.trans hm)))ᶜ,v j=1) :
    ∃ (d : Fin m → ℕ) (f : (Fin m ⊕ (Σ i, Fin (d i))) ≃ Fin n),
      pileHeadEmbedding f (Fin.castLEEmb hrm)=Fin.castLEEmb (hrm.trans hm) ∧
      (∀ i, Antitone (fun j : Fin (d i) => v (f (.inr ⟨i,j⟩)))) ∧
      (∀ i, |(∑ j : Fin (d i),v (f (.inr ⟨i,j⟩)))-p i|≤(1+(m:ℝ))*A) ∧
      ∀ i, (1-(m:ℝ)*A)*p i-A≤∑ j : Fin (d i),v (f (.inr ⟨i,j⟩)) := by
  let H := matchedPositions (Fin.castLEEmb (hrm.trans hm))
  let M := matchedPositions (Fin.castLEEmb hm)
  have hsub : H⊆M := fun j hj => (mem_initial_heads hm j).mpr
    (((mem_initial_heads (hrm.trans hm) j).mp hj).trans_le hrm)
  let a (z : Fin (n-m)) : Fin n := ⟨m+z.val,by have := z.isLt; omega⟩
  let w := v ∘ a
  have htail z : a z∈Mᶜ := mem_compl.mpr (fun h => (by
    have := (mem_initial_heads hm (a z)).mp h; dsimp [a] at this; omega))
  have hw : ∑ z,w z=∑ j∈Mᶜ,v j := by
    apply sum_bij (fun z _ => a z)
    · exact fun z _ => htail z
    · intro i _ j _ hij; apply Fin.ext
      have he := congrArg Fin.val hij
      change m+i.val=m+j.val at he
      omega
    · intro j hj
      have hmj : m≤j.val := le_of_not_gt (fun h => (mem_compl.mp hj) ((mem_initial_heads hm j).mpr h))
      exact ⟨⟨j.val-m,by have := j.isLt; omega⟩,mem_univ _,Fin.ext (by dsimp [a]; omega)⟩
    · exact fun _ _ => rfl
  let R := Hᶜ \ Mᶜ
  have eq : (∑ j∈R,v j)+(∑ z,w z)=1 := by
    rw [hw,show R=Hᶜ \ Mᶜ from rfl,Finset.sum_sdiff (compl_subset_compl.mpr hsub),mass]
  have lo : 0≤∑ j∈R, v j := sum_nonneg (fun j _ => (hv j).le)
  have up : (∑ j∈R,v j)≤(m:ℝ)*A := by
    have h := sum_le_sum (s := R) (fun j hj => cap j (mem_sdiff.mp hj).1)
    simp only [sum_const,nsmul_eq_mul] at h
    have sub : R⊆M := fun j hj => by simpa using (mem_sdiff.mp hj).2
    have card : R.card≤m := (card_le_card sub).trans_eq (by simp [M,matchedPositions])
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card) hA)
  obtain ⟨d,F,E,hE,hF,hord,herr⟩ := sorted_contrast_piles p hp hpm w (fun j => hv _)
    (fun i j hij => hs (show a i≤a j from Nat.add_le_add_left hij m)) A hA
    (fun j => cap _ ((compl_subset_compl.mpr hsub) (htail j)))
  let f := E.trans (finCongr (show m+(n-m)=n by omega))
  have haxis i j : f (.inr ⟨i,j⟩)=a (F ⟨i,j⟩) := by
    apply Fin.ext
    simp only [f,Equiv.trans_apply,hF,finCongr_apply,Fin.val_cast,Fin.val_natAdd,a]
  refine ⟨d,f,?_,?_,?_,?_⟩
  · ext j
    change (f (.inl ((Fin.castLEEmb hrm) j))).val=j.val
    simp [f,hE]
  · intro i a b hab; simpa only [haxis,w,Function.comp_apply] using hord i hab
  · intro i
    simp_rw [haxis]
    change |(∑ j, w (F ⟨i,j⟩))-p i|≤_
    have hp1 : p i≤1 := (single_le_sum (s := univ) (fun j _ => hp j) (mem_univ i)).trans_eq hpm
    have gap : |p i*(∑ z,w z)-p i|≤(m:ℝ)*A := by
      rw [show p i*(∑ z,w z)-p i= -(p i*(∑ j∈R,v j)) by nlinarith only [congrArg (fun x => p i*x) eq],
        abs_neg,abs_of_nonneg (mul_nonneg (hp i) lo)]
      exact (mul_le_of_le_one_left lo hp1).trans up
    linarith only [abs_sub_le (∑ j,w (F ⟨i,j⟩)) (p i*(∑ z,w z)) (p i),herr i,gap]
  · intro i
    simp_rw [haxis]
    change (1-(m:ℝ)*A)*p i-A≤∑ j,w (F ⟨i,j⟩)
    nlinarith only [(abs_le.mp (herr i)).1,mul_le_mul_of_nonneg_right up (hp i),
      congrArg (fun z : ℝ => z*p i) eq]

theorem pack_initial_spectrum {n m r : ℕ} (hrm : r≤m) (hm : m≤n)
    (v : Fin n → ℝ) (hv : ∀ i, 0<v i) (hs : Antitone v)
    (p : Fin m → ℝ) (hp : ∀ i, 0≤p i) (hpm : ∑ i,p i=1)
    (A : ℝ) (hA : 0≤A)
    (cap : ∀ j, j∈(matchedPositions (Fin.castLEEmb (hrm.trans hm)))ᶜ → v j≤A)
    (mass : ∑ j∈(matchedPositions (Fin.castLEEmb (hrm.trans hm)))ᶜ,v j=1) :
    ∃ (d : Fin m → ℕ) (f : (Fin m ⊕ (Σ i, Fin (d i))) ≃ Fin n),
      pileHeadEmbedding f (Fin.castLEEmb hrm)=Fin.castLEEmb (hrm.trans hm) ∧
      (∀ i, Antitone (fun j : Fin (d i) => v (f (.inr ⟨i,j⟩)))) ∧
      ∀ i, |(∑ j : Fin (d i),v (f (.inr ⟨i,j⟩)))-p i|≤(1+(m:ℝ))*A := by
  obtain ⟨d,f,he,ho,hl,_⟩ := pack_initial_spectrum_refined hrm hm v hv hs p hp hpm A hA cap mass
  exact ⟨d,f,he,ho,hl⟩

end
end VolumePaper.FixedEnd
