import VolumePaper.PairEndPairCost
import VolumePaper.PairEndReserve

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

noncomputable def finiteRepCost (t p q di dj c c' : ℝ) :=
  (2*t*p*q+di*q+dj*p)/(t^2*p*q+t*di*q+t*dj*p+di*dj-c*c')

/-- All group-pair estimates from the replicated atom formula lift through
the physical inverse spectrum in one orthogonal orientation. The sorted
reserve accommodates arbitrary internally multiscale inverse tails. -/
theorem ordered_atom_core_floor {n r a d l : ℕ} (hN : r+a=n) (hd : d≤r)
    (hn : 2≤n) (ha : 0<a) (w : Fin n → ℝ) (hw : ∀i,0<w i)
    (norm : ∑i,w i=1) (ord : Antitone w) (U : RMat l d) (hU : Parseval U)
    (b : Fin l → ℕ) (hb : ∀i,0<b i) (F : (Σ i : Fin l, Fin (b i)) ≃ Fin r) (L : ℝ) :
    let head := fun i : Fin d => w (Fin.castLE (show d≤n by omega) i)
    let T := 1-∑i,head i
    let C := U*diagonal head*Uᵀ
    (∀ i j, L≤finiteRepCost (T/a) (b i) (b j) (C i i) (C j j) (C i j) (C j i)) →
      min L ((a:ℝ)/T)≤x (fun i => (w i)⁻¹) (n-2) := by
  classical
  let head := fun i : Fin d => w (Fin.castLE (show d≤n by omega) i)
  let T := 1-∑i,head i
  let C := U*diagonal head*Uᵀ
  let E := atomReserveIndex d hN hd
  let primary (i : Fin r) := w (E (.inl i))
  let reserve (i : Fin a) := w (E (.inr i))
  let m := ∑i,reserve i
  let e := Fin.castLEEmb hd
  let W := repeatedRows U b F
  letI : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  have ha' : 0<(a:ℝ) := by exact_mod_cast ha
  have hm : 0<m := sum_pos (fun i _ => hw _) univ_nonempty
  have hpri : (∑i,primary i)+m=1 := by
    have hh := E.sum_comp w
    rw [Fintype.sum_sum_type,norm] at hh
    exact hh
  have coincide (i : Fin d) : primary (e i)=head i := by
    change w ⟨if i.val<d then i.val else i.val+a,_⟩=w ⟨i.val,_⟩
    simp [i.isLt]
  have hmT : m≤T := by
    have hh := sum_le_sum_of_subset_of_nonneg (f:=primary) (subset_univ (univ.map e))
      (fun i _ _ => (hw _).le)
    rw [sum_map] at hh
    simp only [coincide] at hh
    dsimp only [T]; linarith only [hh,hpri]
  have hT := hm.trans_le hmT
  have cap (i : Fin r) : primary i≤T/a+markedHead e head i := by
    by_cases hi : i.val<d
    · let j : Fin d := ⟨i.val,hi⟩
      have hj : e j=i := Fin.ext rfl
      have hp : 0≤T/a := div_nonneg hT.le ha'.le
      have heq : markedHead e head (e j)=head j := by
        simp [markedHead,e.injective.eq_iff]
      rw [←hj,heq,coincide]
      linarith
    · have hmark : markedHead e head i=0 := by
        apply sum_eq_zero
        intro j _
        have hu : e j≠i := fun h => hi ((congrArg Fin.val h) ▸ j.isLt)
        simp [hu]
      rw [hmark,add_zero]
      apply (le_div_iff₀ ha').2
      have hcomp (q : Fin a) : primary i≤reserve q := by
        apply ord
        change d + q.val ≤ if i.val < d then i.val else i.val+a
        simp [hi]; omega
      have H : (a:ℝ)*primary i≤m := by
        simpa [m] using sum_le_sum (s:=univ) (fun q _ => hcomp q)
      linarith only [H,hmT]
  obtain ⟨Q,hQ,_,G⟩ := marked_core_protector e W (repeated_rows_parseval U hU b hb F)
    head (fun i => (hw _).le) primary (fun i => hw _) (div_pos hT ha') cap
  change (∀ i j,L≤finiteRepCost (T/a) (b i) (b j) (C i i) (C j j) (C i j) (C j i)) →
    min L ((a:ℝ)/T)≤x (fun i => (w i)⁻¹) (n-2)
  intro H
  have hh (J : Finset (Fin r)) (hJ : J.card=2) : L≤(principal (orientation primary Q) J)⁻¹.trace := by
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hJ
    obtain ⟨⟨ii,u⟩,rfl⟩ := F.surjective i
    obtain ⟨⟨jj,v⟩,rfl⟩ := F.surjective j
    refine le_trans ?_ (G _)
    rw [replicated_pair_trace U b hb F head (T/a) ii jj u v hij]
    exact H ii jj
  have lower := core_reserve_protector hn ha E w hw Q hQ L hh
  exact (min_le_min le_rfl (div_le_div_of_nonneg_left ha'.le hm hmT)).trans lower

end VolumePaper.PairEnd

