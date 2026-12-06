import VolumePaper.DiffuseMean
import VolumePaper.Comparisons
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

namespace VolumePaper.Model
open Finset VolumePaper.Diffuse
open scoped BigOperators
noncomputable section

private theorem binary_sum {ι : Type*} (w : ι → ℝ) (S : Finset ι)
    (h : ∀ i ∈ S, w i=0 ∨ w i=1) :
    ∑ i ∈ S,w i = ((S.filter (fun i => w i=1)).card:ℝ) := by
  classical
  have E := sum_subset (filter_subset (fun i => w i=1) S) (f := w) (fun i hi hnot => by
    rcases h i hi with H|H
    · exact H
    · exact (hnot (mem_filter.mpr ⟨hi,H⟩)).elim)
  rw [← E]
  simpa using sum_congr (s₁ := S.filter (fun i => w i=1)) rfl (fun i hi => (mem_filter.mp hi).2)

private theorem binary_esp {ι : Type*} (w : ι → ℝ) (S : Finset ι)
    (h : ∀ i ∈ S, w i=0 ∨ w i=1) (j : ℕ) :
    espOn w S j = ((S.filter (fun i => w i=1)).card.choose j : ℝ) := by
  classical
  let U := S.filter (fun i => w i=1)
  have inc : U.powersetCard j ⊆ S.powersetCard j := by
    intro J hj
    obtain ⟨hJ,hc⟩ := mem_powersetCard.mp hj
    exact mem_powersetCard.mpr ⟨hJ.trans (filter_subset _ _),hc⟩
  have zero (J : Finset ι) (hj : J∈S.powersetCard j) (hz : J∉U.powersetCard j) :
      ∏ i ∈ J,w i=0 := by
    obtain ⟨hJ,hc⟩ := mem_powersetCard.mp hj
    have hsub : ¬ J⊆U := fun hh => hz (mem_powersetCard.mpr ⟨hh,hc⟩)
    obtain ⟨i,hi,hh⟩ := not_subset.mp hsub
    apply prod_eq_zero hi
    rcases h i (hJ hi) with H|H
    · exact H
    · exact (hh (mem_filter.mpr ⟨hJ hi,H⟩)).elim
  unfold espOn
  rw [← sum_subset inc zero]
  have E := sum_congr (s₁ := U.powersetCard j) rfl (fun J hj =>
    prod_eq_one (f := w) (fun i hi => (mem_filter.mp ((mem_powersetCard.mp hj).1 hi)).2))
  simpa [U] using E

private theorem packed_values {r t : ℕ} (f : Fin r → ℝ) (p : Fin r)
    (hbin : ∀ i, i≠p → f i=0 ∨ f i=1) :
    ∃ s : ℕ, (∑ i, f i) = (s:ℝ)+f p ∧
      ∀ j : ℕ, elementary (Fin.append f (fun _ : Fin t => 1)) (j+1) =
        ((s+t).choose (j+1) : ℝ) + f p * ((s+t).choose j : ℝ) := by
  classical
  let w := Fin.append f (fun _ : Fin t => (1:ℝ))
  let P := p.castAdd t
  let S := (univ : Finset (Fin (r+t))).erase P
  let A := (univ : Finset (Fin r)).erase p
  let s := (A.filter (fun i => f i=1)).card
  have ha (i) (hi : i∈A) : f i=0 ∨ f i=1 := hbin i (mem_erase.mp hi).1
  have hu : (∑ i, f i)=(s:ℝ)+f p := by
    rw [← sum_erase_add univ f (mem_univ p), binary_sum f A ha]
  have hb (i) (hi : i∈S) : w i=0 ∨ w i=1 := by
    revert hi
    refine Fin.addCases (fun j hj => ?_) (fun j _ => ?_) i
    · rw [show w (Fin.castAdd t j)=f j from Fin.append_left ..]
      apply hbin j
      rintro rfl
      exact (notMem_erase _ _ hj)
    · exact Or.inr (Fin.append_right ..)
  have hW : (∑ i, w i) = (∑ i, f i)+(t:ℝ) := by
    rw [Fin.sum_univ_add]
    simp [w]
  have hp : w P=f p := Fin.append_left ..
  have hcs : (S.filter (fun i => w i=1)).card=s+t := by
    have H := sum_erase_add univ w (mem_univ P)
    rw [hW,hu,hp,binary_sum w S hb] at H
    exact_mod_cast (show ((S.filter (fun i => w i=1)).card:ℝ)=(s:ℝ)+t by linarith only [H])
  refine ⟨s,hu,fun j => ?_⟩
  have e := esp_insert w (show P∉S from notMem_erase _ _) j
  rw [binary_esp w S hb,binary_esp w S hb,hcs,hp] at e
  simpa [S,w,elementary,espOn] using e

/-- The normalized harmonic-prefix comparison after packing the head,
with an arbitrary location for the single possible fractional entry. -/
theorem universal_packed {r t : ℕ} (hr : 1≤r) (f : Fin r → ℝ)
    (hf : ∀ i, 0≤f i ∧ f i≤1)
    (hp : ∃ p : Fin r, ∀ i, i≠p → f i=0 ∨ f i=1) (hu : 0<∑ i, f i) :
    ((r:ℝ)+t)/(t+1) * elementary (Fin.append f (fun _ : Fin t => 1)) t ≤
      ((r:ℝ)/(∑ i, f i)+t)*elementary (Fin.append f (fun _ : Fin t => 1)) (t+1) := by
  classical
  obtain ⟨p,hp⟩ := hp
  obtain ⟨s,hs,vals⟩ := packed_values (t := t) f p hp
  let w := Fin.append f (fun _ : Fin t => (1:ℝ))
  let z := f p
  let a := ((s+t).choose t : ℝ)
  let u := (s:ℝ)+z
  change (∑ i, f i) = u at hs
  have hup : 0<u := hs ▸ hu
  have hz : 0≤z := (hf p).1
  have hz' : z≤1 := (hf p).2
  have hs1 : 0 < (s:ℝ)+1 := by positivity
  have mt : 0 < (t:ℝ)+1 := by positivity
  have hrem : 0 < (s:ℝ)+1+t*z := by positivity
  have ht0 : elementary w t = a*((s:ℝ)+1+t*z)/((s:ℝ)+1) := by
    cases t with
    | zero => simp [elementary,a,w,hs1.ne']
    | succ j =>
      rw [vals j]
      have recurrence := Nat.choose_succ_right_eq (s+(j+1)) j
      rw [show s+(j+1)-j=s+1 by omega] at recurrence
      have rr : ((s+(j+1)).choose (j+1):ℝ)*((j:ℝ)+1) =
          ((s+(j+1)).choose j:ℝ)*((s:ℝ)+1) := by exact_mod_cast recurrence
      rw [eq_div_iff hs1.ne']
      dsimp only [a,z]
      push_cast
      nlinarith only [congrArg (fun x : ℝ => x*f p) rr]
  have ht1 : elementary w (t+1) = a*((s:ℝ)+((t:ℝ)+1)*z)/((t:ℝ)+1) := by
    rw [vals t,eq_div_iff mt.ne']
    have recurrence := Nat.choose_succ_right_eq (s+t) t
    rw [show s+t-t=s by omega] at recurrence
    have rr : ((s+t).choose (t+1):ℝ)*((t:ℝ)+1) = a*s := by dsimp [a]; exact_mod_cast recurrence
    dsimp only [z,a] at *
    nlinarith only [rr]
  have hr' : (1:ℝ)≤r := by exact_mod_cast hr
  have H := VolumePaper.harmonic_packed ((r:ℝ)-1) ((t:ℝ)+1) (by linarith) (le_add_of_nonneg_left (Nat.cast_nonneg t)) s z hz hz' hup
  have eqL : (r:ℝ)-1+(t+1)=r+t := by ring
  simp only [eqL,sub_add_cancel,add_sub_cancel_right] at H
  have hmul : 0≤ a*((s:ℝ)+1+t*z)/((s:ℝ)+1) := by dsimp [a]; positivity
  have HH := mul_le_mul_of_nonneg_right H hmul
  change ((r:ℝ)+t)/(t+1)*elementary w t ≤ ((r:ℝ)/(∑ i,f i)+t)*elementary w (t+1)
  rw [ht0,ht1,hs]
  apply le_trans HH
  apply le_of_eq
  dsimp only [u]
  field_simp [hrem.ne',hs1.ne',mt.ne',show (s:ℝ)+z≠0 from hup.ne']
 

#print axioms universal_packed
end
end VolumePaper.Model
