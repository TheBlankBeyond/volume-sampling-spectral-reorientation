import VolumePaper.MultiEndWeightScreen
import VolumePaper.MultiEndReserveBudget

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

/-- The harmonic screen gives a tighter first-tail cap in the range
where k dominates the square of the normalized game budget. -/
theorem first_atom_sharp_cap {k m : ℕ} (hk : 0<k) (hm : 0<m) (v : Fin (k+m)→ℝ) (vp : ∀i,0<v i)
    (hs : Antitone v) (norm : elementary v (k+1)=elementary v k)
    {S H : ℝ} (s1 : 1≤S) (sH : S≤H) (weight : tailWeight v≤S) (pay : x v k≤H)
    (large : 202500*H^2≤k) :
    (k:ℝ)*v ⟨k,by omega⟩ ≤ (2001/1000:ℝ)*H*S := by
  let a := v ⟨k,by omega⟩
  have ap : 0<a := vp _
  have Hp : 0<H := by linarith only [s1,sH]
  have Sp : 0<S := by linarith only [s1]
  have W0 : 0≤tailWeight v := by
    apply sum_nonneg
    intro i _
    exact div_nonneg (vp _).le (by have := vp (i.natAdd k); positivity)
  have sa := first_tail_budget hk hm v vp hs norm
  change (k+1:ℝ)*a≤x v k*(tailWeight v*(1+a)+1) at sa
  have ub := sa.trans (mul_le_mul pay (add_le_add (mul_le_mul_of_nonneg_right weight (by linarith : 0≤1+a)) le_rfl)
    (by positivity) Hp.le)
  have HS := mul_le_mul_of_nonneg_left sH Hp.le
  have sc : 202500*(H*S)≤k := by nlinarith only [large,HS]
  have bound := mul_le_mul_of_nonneg_right sc ap.le
  have Hle := mul_le_mul_of_nonneg_left s1 Hp.le
  change (k:ℝ)*a ≤ (2001/1000:ℝ)*H*S
  nlinarith only [ub,bound,Hle,ap,Hp,Sp,mul_nonneg Hp.le Sp.le]

/-- Threshold at arbitrary positive L. Both the exact suffix cardinality
and the sorted labels of the strong head segment are retained. -/
theorem sharp_head_cut {k : ℕ} (v : Fin k→ℝ) (vp : ∀i,0<v i) (hs : Antitone v)
    {L W : ℝ} (lp : 0<L) (mass : (∑i,1/(1+v i))≤W) :
    ∃l : ℕ,l≤k ∧ (l:ℝ)≤(1+L)*W ∧ ∀i : Fin k,i.val<k-l → L≤v i := by
  classical
  let C := univ.filter (fun i : Fin k => v i/L<1)
  let l := C.card
  have lk : l≤k := C.card_le_univ.trans_eq (Fintype.card_fin k)
  have cut (i : Fin k) (mem : i∈C) : v i<L := by
    have less := (mem_filter.mp mem).2
    exact (div_lt_one lp).mp less
  have all := sum_le_sum (s:=C) (fun i hi => (show 1≤(1+L)*(1/(1+v i)) by
    rw [←mul_div_assoc,mul_one,one_le_div (by have := vp i; positivity)]
    linarith only [cut i hi]))
  rw [sum_const,←mul_sum,nsmul_eq_mul,mul_one] at all
  have budget : (∑i∈C,1/(1+v i))≤W :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>by have := vp i; positivity)).trans mass
  refine ⟨l,lk,all.trans (mul_le_mul_of_nonneg_left budget (by linarith)),?_⟩
  intro i hi
  have sort : Antitone (fun i => v i/L) := fun _ _ le => div_le_div_of_nonneg_right (hs le) lp.le
  have h := strong_before_weak_suffix (fun j=>v j/L) sort i hi
  exact (one_le_div lp).mp h

#print axioms first_atom_sharp_cap
#print axioms sharp_head_cut
end VolumePaper.MultiEnd
