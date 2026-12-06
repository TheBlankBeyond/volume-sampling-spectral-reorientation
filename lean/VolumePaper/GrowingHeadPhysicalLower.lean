import VolumePaper.MultiEndPiledTheorem
import VolumePaper.MultiEndCyclic
import VolumePaper.MultiEndConverseFinite
import VolumePaper.DesignWhitening

namespace VolumePaper.ExpansionSpectralMean
open Finset Matrix VolumePaper.Model VolumePaper.MultiEnd
open scoped BigOperators
noncomputable section

/-- Protect both the head and tail with the same orientation. The finite
loss in pile loads covers the reserved contrast modes and cyclic spread. -/
theorem growing_head_physical_lower {k m N : ℕ} (hk : 0<k) (hN : k<N)
    (hNm : N<k+m) (a : Fin (k+m) → ℝ) (ha : ∀ i,0<a i)
    (order : Antitone a) (A : ℝ) (hA : 0≤A)
    (cap : ∀ j : Fin m, a (j.natAdd k)≤A)
    (mass : (∑ j : Fin m,a (j.natAdd k))=1) (hbudget : (2*(N:ℝ)-(k:ℝ))*A<1)
    (U : RMat N k) (hU : Parseval U) :
    let η := (1-(2*(N:ℝ)-(k:ℝ))*A)/(N:ℝ)
    let L := a ⟨k-1,by omega⟩
    1-(k:ℝ)*A+η*basisCost U/(1+η*basisCost U/L) ≤ x a k := by
  classical
  have hs : N-k≤m := by omega
  have hm' : 0<m-(N-k) := by omega
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  let cast : Fin (N-k) ↪ Fin m := Fin.castLEEmb hs
  let comp := univ.map cast
  let e : Fin (m-(N-k)) ↪ Fin m :=
    Fin.natAddEmb (N-k) |>.trans (Fin.castOrderIso (by omega : N-k+(m-(N-k))=m)).toOrderEmbedding.toEmbedding
  have eval (j : Fin (m-(N-k))) : (e j).val=N-k+j.val := rfl
  have nc : comp.card=N-k := by simp [comp]
  have ce (j : Fin m) : j∈comp ↔ j.val<N-k := by
    constructor
    · intro h
      obtain ⟨i,_,eq⟩ := mem_map.mp h
      exact (congrArg Fin.val eq) ▸ i.isLt
    · intro h
      exact mem_map.mpr ⟨⟨j.val,h⟩,mem_univ _,Fin.ext rfl⟩
  have ec : univ.map e=compᶜ := by
    ext j
    simp only [mem_map,mem_univ,true_and,mem_compl,ce]
    constructor
    · rintro ⟨u,hu⟩
      have h := congrArg Fin.val hu
      rw [eval] at h
      omega
    · intro h
      refine ⟨⟨j.val-(N-k),by have := j.isLt; omega⟩,Fin.ext ?_⟩
      rw [eval]
      change N-k+(j.val-(N-k))=j.val
      omega
  let w (j : Fin (m-(N-k))) := a ((e j).natAdd k)
  have wo : Antitone w := by
    intro i j hij
    apply order
    change k+(e i).val≤k+(e j).val
    rw [eval,eval]
    exact Nat.add_le_add_left (Nat.add_le_add_left hij _) _
  have mw : 1-(N-k:ℕ)*A≤∑ j,w j := by
    have hsmall : (∑ j∈comp,a (j.natAdd k))≤(N-k:ℕ)*A := by
      simpa [nc] using (sum_le_sum (s:=comp) (fun j _ => cap j))
    have total := sum_add_sum_compl comp (fun j => a (j.natAdd k))
    rw [mass,←ec,sum_map univ e (fun j => a (j.natAdd k))] at total
    change (∑ j ∈ comp,a (j.natAdd k))+(∑ j,w j)=1 at total
    linarith
  obtain ⟨pieces,apart,_,loads⟩ := cyclic_pile_mass (by omega : 0<N) hm' w
    (fun j => (ha _).le) wo
  let pile (i : Fin N) := (pieces i).map e
  have dis (i j : Fin N) (hij : i≠j) : Disjoint (pile i) (pile j) := by
    simpa only [pile,disjoint_map] using apart i j hij
  have free (i : Fin N) : Disjoint comp (pile i) := by
    apply disjoint_left.mpr
    intro j hj hb
    have h' : j∈univ.map e := map_subset_map.mpr (subset_univ (pieces i)) hb
    rw [ec,mem_compl] at h'
    exact h' hj
  let η := (1-(2*(N:ℝ)-(k:ℝ))*A)/(N:ℝ)
  have hp : 0<η := div_pos (sub_pos.mpr hbudget) hNp
  have hl (i : Fin N) : η≤∑ j∈pile i,a (j.natAdd k) := by
    change η≤∑ j∈(pieces i).map e,a (j.natAdd k)
    rw [sum_map]
    change (1-(2*(N:ℝ)-(k:ℝ))*A)/(N:ℝ)≤∑ j∈pieces i,w j
    apply (div_le_iff₀ hNp).mpr
    have c := mul_le_mul_of_nonneg_left (cap (e ⟨0,hm'⟩)) hNp.le
    rw [mul_comm]
    have en : ((N-k:ℕ):ℝ)=(N:ℝ)-(k:ℝ) := Nat.cast_sub hN.le
    rw [en] at mw
    change (N:ℝ)*w ⟨0,hm'⟩≤(N:ℝ)*A at c
    have step := loads i
    ring_nf at mw step ⊢
    linarith only [step,mw,c]
  let idN : Fin (N*1) ≃ Fin N := finCongr (Nat.mul_one N)
  have physical := direct_comparison_piles (g:=1) (l:=0) (by decide) hk hN.le
    (by simp) a ha order comp (by simpa using nc) (pile ∘ idN)
    (fun i j hij => dis _ _ (fun h => hij (idN.injective h))) (fun i => free (idN i))
    hp (fun i => hl (idN i)) U hU
  have tail : 1-(k:ℝ)*A≤∑ j : Fin m,if k≤j.val then a (j.natAdd k) else 0 := by
    let F := univ.filter (fun j : Fin m => j.val<k)
    have card : F.card≤k := by
      have c : F.card≤(univ : Finset (Fin k)).card := by
        apply card_le_card_of_injOn (fun (i : Fin m) => (⟨i.val%k,Nat.mod_lt _ hk⟩ : Fin k)) (fun i _ => mem_univ _)
        intro i hi j hj eq
        have a := (mem_filter.mp hi).2
        have b := (mem_filter.mp hj).2
        exact Fin.ext (by simpa [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using congrArg Fin.val eq)
      simpa using c
    have head' : (∑ j∈F,a (j.natAdd k))≤(F.card:ℝ)*A := by
      simpa using (sum_le_sum (s:=F) (fun j _ => cap j))
    have head : (∑ j∈F,a (j.natAdd k))≤(k:ℝ)*A :=
      head'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card) hA)
    have tot := sum_add_sum_compl F (fun j => a (j.natAdd k))
    rw [mass] at tot
    rw [←sum_filter]
    have fe : univ.filter (fun j : Fin m => k≤j.val)=Fᶜ := by ext j; simp [F,not_lt]
    rw [fe]
    linarith
  let L := a ⟨k-1,by omega⟩
  have lp : 0<L := ha _
  have sc : η*basisCost U/(1+η*basisCost U/L)≤L := by
    have non : 0≤η*basisCost U := mul_nonneg hp.le (VolumePaper.Ridge.basisCost_nonneg U)
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ L+η*basisCost U := by linarith
      _ = _ := by field_simp [lp.ne']
  simp only [Nat.mul_one,Nat.sub_self,Nat.cast_one,one_mul,if_true,Nat.sub_zero] at physical
  change _ + min L _ ≤ _ at physical
  rw [min_eq_right sc] at physical
  exact (add_le_add tail le_rfl).trans physical

#print axioms growing_head_physical_lower

theorem growing_head_lower_worst_frame {k m N : ℕ} (hk : 0<k) (hN : k<N)
    (hNm : N<k+m) (a : Fin (k+m) → ℝ) (ha : ∀ i,0<a i)
    (order : Antitone a) (A : ℝ) (hA : 0≤A)
    (cap : ∀ j : Fin m, a (j.natAdd k)≤A)
    (mass : (∑ j : Fin m,a (j.natAdd k))=1) (hbudget : (2*(N:ℝ)-(k:ℝ))*A<1) :
    let η := (1-(2*(N:ℝ)-(k:ℝ))*A)/(N:ℝ)
    let L := a ⟨k-1,by omega⟩
    1-(k:ℝ)*A+η*B N k/(1+η*B N k/L) ≤ x a k := by
  dsimp only
  let η := (1-(2*(N:ℝ)-(k:ℝ))*A)/(N:ℝ)
  let L := a ⟨k-1,by omega⟩
  let X := x a k-(1-(k:ℝ)*A)
  have ηp : 0<η := div_pos (sub_pos.mpr hbudget) (by exact_mod_cast (show 0<N by omega))
  have Lp : 0<L := ha _
  have Bp : 0≤B N k := Real.sSup_nonneg (by
    rintro _ ⟨U,_,rfl⟩
    exact VolumePaper.Ridge.basisCost_nonneg U)
  change 1-(k:ℝ)*A+η*B N k/(1+η*B N k/L) ≤ x a k
  have legal (b : ℝ) (hb : 0≤b) : (η*b)/(1+η*b/L) ≤ X ↔ η*(1-X/L)*b≤X := by
    rw [div_le_iff₀ (by positivity : 0<1+η*b/L)]
    have eq : η*(1-X/L)*b = η*b-X*(η*b/L) := by ring
    rw [eq]
    constructor <;> intro h <;> linarith only [h]
  have final : (η*B N k)/(1+η*B N k/L)≤X := by
    by_cases hX : X<L
    · have pos : 0<η*(1-X/L) := mul_pos ηp (sub_pos.mpr ((div_lt_one Lp).mpr hX))
      have sup : B N k ≤ X/(η*(1-X/L)) := by
        apply csSup_le
        · obtain ⟨U,hU⟩ := VolumePaper.ProjectorLimit.exists_parseval hN.le
          exact ⟨_,U,hU,rfl⟩
        rintro _ ⟨U,hU,rfl⟩
        apply (le_div_iff₀ pos).mpr
        rw [mul_comm]
        apply (legal _ (VolumePaper.Ridge.basisCost_nonneg U)).mp
        have phys := growing_head_physical_lower hk hN hNm a ha order A hA cap mass hbudget U hU
        change 1-(k:ℝ)*A+η*basisCost U/(1+η*basisCost U/L)≤x a k at phys
        dsimp only [X]
        linarith only [phys]
      exact (legal _ Bp).mpr (by simpa [mul_comm] using (le_div_iff₀ pos).mp sup)
    · apply (div_le_iff₀ (by positivity)).mpr
      have z : η*B N k≤L*(1+η*B N k/L) := by
        rw [mul_add,mul_one]
        have eq : L*(η*B N k/L)=η*B N k := by field_simp
        linarith only [eq,Lp]
      exact z.trans (mul_le_mul_of_nonneg_right (le_of_not_gt hX) (by positivity))
  dsimp only [X] at final
  linarith only [final]

#print axioms growing_head_lower_worst_frame

end
end VolumePaper.ExpansionSpectralMean
