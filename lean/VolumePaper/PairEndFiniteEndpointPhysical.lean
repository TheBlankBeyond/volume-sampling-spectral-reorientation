import VolumePaper.PairEndFiniteEndpointData
import VolumePaper.PairEndFiniteEndpointLeaf
import VolumePaper.PairEndFiniteEndpointPhysicalSaving

namespace VolumePaper.PairEnd.FiniteEndpoint
open Finset VolumePaper.Model
noncomputable section

/-- The small-dimensional large-head radius from the finite endpoint partitions. -/
def radius (m : ℕ) : ℚ := if m=3 ∨ m=4 ∨ m=7 then 42 else 21

theorem finite_tail_endpoint {r : ℕ} (v : Fin (2+(r+3))→ℝ) (vp : ∀i,0<v i)
    (ord : Antitone v) (mass : (∑j : Fin (r+3),v (j.natAdd 2))=1) (small : r+3≤21)
    (large : (if r+3=3 ∨ r+3=4 ∨ r+3=7 then (42:ℝ) else 21)≤v ((1:Fin 2).castAdd (r+3))) :
    7/9+2/(9*(roundedTailCount (r+3):ℝ))<rho v 2 := by
  let m := r+3
  let t := fun j : Fin (r+3) => v (j.natAdd 2)
  let A := t 0
  let J := t 1
  let b := v ((1:Fin 2).castAdd (r+3))
  have cut : (4:ℝ)≤radius m := by unfold radius;split <;> norm_num
  have big : (radius m:ℝ)≤b := by
    dsimp only [radius,m,b]
    by_cases h : r+3=3 ∨ r+3=4 ∨ r+3=7
    · rw [if_pos h] at large ⊢; exact_mod_cast large
    · rw [if_neg h] at large ⊢; exact_mod_cast large
  obtain ⟨tree,valid⟩ : ∃tree,check m (radius m) tree (initial m)=true := by
    have rb : r≤18 := by omega
    dsimp only [m]
    interval_cases r
    · exact ⟨_,Data.valid3⟩
    · exact ⟨_,Data.valid4⟩
    · exact ⟨_,Data.valid5⟩
    · exact ⟨_,Data.valid6⟩
    · exact ⟨_,Data.valid7⟩
    · exact ⟨_,Data.valid8⟩
    · exact ⟨_,Data.valid9⟩
    · exact ⟨_,Data.valid10⟩
    · exact ⟨_,Data.valid11⟩
    · exact ⟨_,Data.valid12⟩
    · exact ⟨_,Data.valid13⟩
    · exact ⟨_,Data.valid14⟩
    · exact ⟨_,Data.valid15⟩
    · exact ⟨_,Data.valid16⟩
    · exact ⟨_,Data.valid17⟩
    · exact ⟨_,Data.valid18⟩
    · exact ⟨_,Data.valid19⟩
    · exact ⟨_,Data.valid20⟩
    · exact ⟨_,Data.valid21⟩
  have tp (i) : 0<t i := vp _
  have ant : Antitone t := fun _ _ h => ord (Nat.add_le_add_left h _)
  have mp : 0<(m:ℝ) := by dsimp [m];push_cast;positivity
  have topl : 1≤(m:ℝ)*A := calc
    1 = ∑j,t j := mass.symm
    _ ≤ ∑_j : Fin (r+3),A := sum_le_sum (fun i _ => ant (Fin.zero_le i))
    _ = _ := by simp [m]
  have A1 : A≤1 := mass ▸ single_le_sum (fun j _ => (tp j).le) (mem_univ (0 : Fin (r+3)))
  have JA : J≤A := ant (Fin.zero_le _)
  have init : inside (initial m) A J := by
    dsimp only [inside,initial];push_cast
    exact ⟨(div_le_iff₀ mp).mpr (by linarith only [topl]),A1,(tp _).le,JA.trans A1⟩
  have sum : A+J≤1 := by
    have tail := Fin.sum_univ_succ t
    rw [Fin.sum_univ_succ (fun i : Fin (r+2) => t i.succ)] at tail
    change (∑i,t i)=A+(J+∑i : Fin (r+1),t i.succ.succ) at tail
    have n := sum_nonneg (s:=univ) (fun (i:Fin (r+1)) _ => (tp i.succ.succ).le)
    change (∑i,t i)=1 at mass
    linarith only [tail,mass,n]
  have cap : 1-A≤((m:ℝ)-1)*J := by
    have tot := Fin.sum_univ_succ t
    have bound : (∑i : Fin (r+2),t i.succ)≤∑_i : Fin (r+2),J :=
      sum_le_sum (fun i _ => ant (by change 1 ≤ i.val+1;omega))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
    change (∑i,t i)=1 at mass
    rw [mass] at tot
    change 1=A+_ at tot
    dsimp [m]
    push_cast at bound ⊢
    linarith only [tot,bound]
  obtain ⟨B,k,box,ok⟩ := checked_endpoint_leaf (by dsimp [m];omega : 3≤m) (radius m) tree (initial m) valid init sum JA cap
  have save := endpoint_physical_saving v vp ord mass ok (by linarith only [cut]) big box (by change 0≤1-A-J;linarith only [sum])
  have physical := endpoint_leaf_ratio v vp ord mass ok cut big box save
  apply lt_of_eq_of_lt _ physical
  rw [target_value]
  ring

end
end VolumePaper.PairEnd.FiniteEndpoint

