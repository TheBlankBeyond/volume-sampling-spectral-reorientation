import VolumePaper.PairEndProtector

namespace VolumePaper.PairEnd
open VolumePaper.Model Finset Filter
open scoped Topology BigOperators

/-- In the ordered inverse spectrum reserve the a labels immediately
after the first d. The other r labels, including all d heads, form the core. -/
def atomReserveIndex {n r a : ℕ} (d : ℕ) (hn : r+a=n) (hr : d≤r) :
    (Fin r ⊕ Fin a) ≃ Fin n where
  toFun
    | .inl i => ⟨if i.val<d then i.val else i.val+a,by split <;> omega⟩
    | .inr i => ⟨d+i.val,by omega⟩
  invFun i := if h : i.val<d then .inl ⟨i.val,by omega⟩ else
    if h' : i.val<d+a then .inr ⟨i.val-d,by omega⟩ else .inl ⟨i.val-a,by omega⟩
  left_inv := by
    rintro (i|i)
    · by_cases h : i.val<d
      · simp [h]
      · simp [h,show ¬i.val+a<d by omega,show ¬i.val+a<d+a by omega]
    · simp [show ¬d+i.val<d by omega,show d+i.val<d+a by omega]
  right_inv := by
    intro i
    by_cases h : i.val<d
    · simp [h]
    · by_cases h' : i.val<d+a
      · apply Fin.ext; simp [h,h']; omega
      · apply Fin.ext; simp [h,h',show ¬i.val-a<d by omega]; omega

private def reserveIndex {n r a : ℕ} (hn : r+a=n) (hr : 2≤r) :
    (Fin r ⊕ Fin a) ≃ Fin n := atomReserveIndex 2 hn hr

/-- Explicit finite reserve guarantee for any positive decreasing normalized
inverse spectrum. No internal ordering of scales in its residual mass is
required. The largest a tail entries are assigned to an equalized reserve. -/
theorem ordered_reserve_lower {n r a : ℕ} (hN : r+a=n) (hr : 4≤r) (ha : 0<a)
    (w : Fin n → ℝ) (hw : ∀ i, 0<w i) (hs : ∑ i, w i=1) (ord : Antitone w) :
    let b := w ⟨0,by omega⟩
    let T := 1-b-w ⟨1,by omega⟩
    min (b⁻¹ * PairSharp.F (3*(r/3)) (T/((a:ℝ)*b))) ((a:ℝ)/T) ≤
      x (fun i => (w i)⁻¹) (n-2) := by
  classical
  let E := reserveIndex hN (show 2≤r by omega)
  let d := fun i : Fin r => w (E (.inl i))
  let f := fun i : Fin a => w (E (.inr i))
  let b := w ⟨0,by omega⟩
  let c := w ⟨1,by omega⟩
  let T := 1-b-c
  let m := ∑ j, f j
  have hb : 0<b := hw _
  have ha' : 0<(a:ℝ) := by exact_mod_cast ha
  haveI : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  have hm : 0<m := sum_pos (fun i _ => hw _) univ_nonempty
  have msum : (∑ j, d j)+m=1 := by
    have hh := E.sum_comp w
    rw [Fintype.sum_sum_type,hs] at hh
    exact hh
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  have hi : d i=b := rfl
  have hj : d j=c := rfl
  have hij : i≠j := by simp [i,j]
  have hmT : m ≤ T := by
    have pick := sum_le_sum_of_subset_of_nonneg (f:=d) (subset_univ ({i,j}:Finset (Fin r)))
      (fun k _ _ => (hw _).le)
    rw [sum_pair hij,hi,hj] at pick
    dsimp only [T]; linarith
  have hT := hm.trans_le hmT
  let t := T/((a:ℝ)*b)
  have ht : 0<t := div_pos hT (mul_pos ha' hb)
  let e : Fin 2 ↪ Fin r := Fin.castLEEmb (by omega)
  have cap (u : Fin r) : d u ≤ b*(t + if u ∈ matchedPositions e then 1 else 0) := by
    by_cases hu : u.val<2
    · have mem : u ∈ matchedPositions e := mem_map.mpr ⟨⟨u.val,hu⟩,mem_univ _,Fin.ext rfl⟩
      rw [if_pos mem]
      have hle : d u ≤ b := ord (show (⟨0,by omega⟩ : Fin n) ≤ E (.inl u) from Nat.zero_le _)
      nlinarith only [hle,mul_nonneg hb.le ht.le]
    · have no : u ∉ matchedPositions e := by
        intro mem
        obtain ⟨v,_,hv⟩ := mem_map.mp mem
        have := congrArg Fin.val hv
        change v.val=u.val at this
        omega
      rw [if_neg no,add_zero]
      have H (q : Fin a) : d u ≤ f q := by
        apply ord
        change 2+q.val ≤ if u.val<2 then u.val else u.val+a
        simp [hu]; omega
      have hh := sum_le_sum (s:=univ) (fun q _ => H q)
      have bound : (a:ℝ)*d u ≤ m := by simpa [m] using hh
      rw [show b*t=T/(a:ℝ) by dsimp [t]; field_simp [ha'.ne',hb.ne']]
      exact (le_div_iff₀ ha').2 (by linarith)
  obtain ⟨Q,hQ,hcost⟩ := primary_pair_protector hr e d (fun i => hw _) hb ht cap
  have base := core_reserve_protector (by omega : 2≤n) ha E w hw Q hQ _ hcost
  change min _ ((a:ℝ)/T) ≤ _
  exact (min_le_min le_rfl (div_le_div_of_nonneg_left ha'.le hm hmT)).trans base

end VolumePaper.PairEnd

