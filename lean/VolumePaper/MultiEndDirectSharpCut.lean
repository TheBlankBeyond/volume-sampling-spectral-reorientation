import VolumePaper.MultiEndSharpTailTruncation
import VolumePaper.MultiEndOmissionPowers

namespace VolumePaper.MultiEnd
open Filter Finset VolumePaper.Model
open scoped Topology
noncomputable section

def selectedRetained {k : ℕ} (L : ℝ) (u : Fin k→ℝ) : ℕ :=
  ((univ : Finset (Fin k)).filter (fun i=>L≤u i)).card

theorem selected_retained_cut {k : ℕ} (u : Fin k→ℝ) (vp : ∀i,0<u i)
    (ord : Antitone u) {L : ℝ} (L0 : 0≤L) :
    let r := selectedRetained L u
    r≤k ∧ ((k:ℝ)-r)≤(1+L)*(∑i,1/(1+u i)) ∧
    (∀i : Fin k,i.val<r → L≤u i) := by
  let R := (univ : Finset (Fin k)).filter (fun i=>L≤u i)
  let T := (univ : Finset (Fin k)).filter (fun i=>u i<L)
  have Tr : T=Rᶜ := by ext i;simp [R,T,not_le]
  have r : R.card≤k := by simpa using card_le_univ R
  refine ⟨r,?_,?_⟩
  · have counted : ∑i∈T,(1:ℝ)≤∑i∈T,(1+L)*(1/(1+u i)) := by
      refine sum_le_sum (fun i hi=>?_ )
      rw [←mul_div_assoc,mul_one,le_div_iff₀ (by have := vp i; positivity),one_mul]
      exact add_le_add_right (mem_filter.mp hi).2.le 1
    rw [sum_const,nsmul_eq_mul,mul_one,←mul_sum,Tr,card_compl,Nat.cast_sub (card_le_univ R),
      Fintype.card_fin] at counted
    exact counted.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>by have := vp i;positivity))
      (by positivity))
  · intro i ir
    by_contra! weak
    let e : Fin i.val ↪ Fin k := Fin.castLEEmb i.isLt.le
    have bound : R⊆univ.map e := by
      intro a ha
      have h : L≤u a := (mem_filter.mp ha).2
      have lt : a.val < i.val := by
        by_contra! q
        exact (not_le_of_gt weak) (h.trans (ord q))
      exact mem_map.mpr ⟨⟨a.val,lt⟩,mem_univ _,Fin.ext rfl⟩
    have hd := card_le_card bound
    rw [card_map,card_univ,Fintype.card_fin] at hd
    exact (not_le_of_gt ir) hd

def selectedTailClip {k m : ℕ} (C : ℝ) (v : Fin (k+m)→ℝ) (j : Fin m) : ℝ :=
  min (v (j.natAdd k)) (C/(k:ℝ))

theorem direct_sharp_cut {A ε : ℝ} (Ap : 0<A) (ep : 0<ε) :
    ∃ C M : ℝ,0<C ∧ 0<M ∧ ∃ d : ℕ,∀ k m : ℕ,d≤k → k≤m →
      ∀ v : Fin (k+m)→ℝ,(∀i,0<v i) → Antitone v →
      elementary v (k+1)=elementary v k → Real.sqrt (k:ℝ)*rho v k≤A →
      let r := selectedRetained (omissionRoot k) (fun j : Fin k=>v (j.castAdd m))
      let w := selectedTailClip C v
      let S := ∑j : Fin m,v (j.natAdd k)
      r≤k ∧ ((k:ℝ)-r)≤(1+omissionRoot k)*M ∧
      (∀j : Fin k,j.val<r → omissionRoot k≤v (j.castAdd m)) ∧
      1≤S ∧ S≤M ∧ Antitone w ∧
      (∀j,0<w j ∧ w j≤C/(k:ℝ) ∧ w j≤v (j.natAdd k)) ∧
      S-ε≤∑j,w j := by
  obtain ⟨C,Cp,d₀,heavy⟩ := sharp_tail_truncation Ap ep
  obtain ⟨M,_,Mp,_,d₁,localize⟩ := normalized_physical_localization Ap
  refine ⟨C,M,Cp,Mp,max 1 (max d₀ d₁),?_⟩
  intro k m hd km v vp ord norm budget
  have k0 : 0<k := by omega
  have m0 : 0<m := k0.trans_le km
  have kp : 0<(k:ℝ) := Nat.cast_pos.mpr k0
  have s := normalized_mass_bounds k0 m0 v vp norm
  have A' : Real.sqrt (min k m:ℕ)*rho v k≤A := by rwa [min_eq_left km]
  have sc : d₁≤min k m := by rw [min_eq_left km];omega
  have Mbound := (localize k m sc v vp ord norm A').1
  have G := selected_retained_cut (fun j : Fin k=>v (j.castAdd m)) (fun j=>vp _)
    (fun _ _ h=>ord h) ((omission_root_powers k).1)
  obtain ⟨rle,rpr,heads⟩ := G
  have rpr' := rpr.trans (mul_le_mul_of_nonneg_left (s.2.trans Mbound)
    (add_nonneg zero_le_one (omission_root_powers k).1))
  have heavySum := heavy k m (by rw [min_eq_left km];omega) v vp ord norm A'
  rw [min_eq_left km] at heavySum
  refine ⟨rle,rpr',heads,s.1,Mbound,?_,fun j=>⟨lt_min (vp _) (div_pos Cp kp),min_le_right _ _,
    min_le_left _ _⟩,?_⟩
  · intro i j h
    exact min_le_min (ord (by show k+i.val≤k+j.val;omega)) le_rfl
  · have less (j : Fin m) : v (j.natAdd k)-selectedTailClip C v j≤
        if C/(k:ℝ)<v (j.natAdd k) then v (j.natAdd k) else 0 := by
      unfold selectedTailClip
      split <;> rename_i p
      · rw [min_eq_right p.le]
        exact sub_le_self _ (div_nonneg Cp.le kp.le)
      · rw [min_eq_left (le_of_not_gt p),sub_self]
    have Sum := (sum_le_sum (s:=univ) (fun j _=>less j)).trans heavySum
    rw [sum_sub_distrib] at Sum
    linarith only [Sum]

#print axioms direct_sharp_cut
end
end VolumePaper.MultiEnd
