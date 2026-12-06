import VolumePaper.MultiEndOrder
import VolumePaper.UniversalESP

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model VolumePaper.Diffuse
open scoped BigOperators
noncomputable section

theorem elementary_drop_last {n : ℕ} (v : Fin (n+1)→ℝ) (j : ℕ) :
    elementary v (j+1)=elementary (fun i : Fin n=>v i.castSucc) (j+1)+
      v (Fin.last n)*elementary (fun i : Fin n=>v i.castSucc) j := by
  classical
  let e : Fin n ↪ Fin (n+1) := Fin.castLEEmb (Nat.le_succ n)
  let S := (univ : Finset (Fin (n+1))).erase (Fin.last n)
  have map : S=(univ : Finset (Fin n)).map e := by
    ext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [S,mem_erase,ne_eq,mem_univ,and_true,not_true_eq_false,mem_map,false_iff]
      rintro ⟨a,_,h⟩
      have h' := congrArg Fin.val h
      change a.val=n at h'
      omega
    · have no : (Fin.castSucc j)≠Fin.last n := Fin.castSucc_ne_last j
      simp only [S,mem_erase,mem_univ,and_true,no,true_iff,mem_map]
      exact ⟨fun _=>⟨j,trivial,rfl⟩,fun _=>no⟩
  have eq (l : ℕ) : espOn v S l=elementary (fun i : Fin n=>v i.castSucc) l := by
    rw [map]
    unfold espOn elementary
    rw [powersetCard_map,sum_map]
    apply sum_congr rfl
    intro I _
    change (∏ i∈I.map e,v i)=_
    rw [prod_map]
    rfl
  have c := esp_insert v (notMem_erase (Fin.last n) (univ : Finset (Fin (n+1)))) j
  change espOn v (insert (Fin.last n) S) (j+1)=espOn v S (j+1)+v (Fin.last n)*espOn v S j at c
  rw [eq,eq,show insert (Fin.last n) S=univ from insert_erase (mem_univ _)] at c
  exact c

/-- Adding a positive last eigenvalue increases the ordinary volume
sampling mean by at most k+1 times that eigenvalue. -/
theorem appended_mean_upper {n k : ℕ} (hk : 0<k) (fit : k<n)
    (v : Fin (n+1)→ℝ) (vp : ∀i,0<v i) :
    y v k≤y (fun i : Fin n=>v i.castSucc) k+((k:ℝ)+1)*v (Fin.last n) := by
  let w (i : Fin n) := v i.castSucc
  have wp (i) : 0<w i := vp _
  have e : elementary v k=elementary w k+v (Fin.last n)*elementary w (k-1) := by
    have H := elementary_drop_last v (k-1)
    rwa [Nat.sub_add_cancel (by omega : 1≤k)] at H
  have pos : 0<elementary w k := universal_elementary_positive fit.le w wp
  have non : 0≤elementary w (k-1) := (universal_elementary_positive (by omega) w wp).le
  have added : elementary w k≤elementary v k :=
    e ▸ le_add_of_nonneg_right (mul_nonneg (vp _).le non)
  have top : 0≤elementary v (k+1) := (universal_elementary_positive (by omega) v vp).le
  have H := div_le_div_of_nonneg_left top pos added
  have up : elementary v (k+1)/elementary v k ≤
      elementary w (k+1)/elementary w k+v (Fin.last n) := by
    apply H.trans_eq
    conv_lhs => rw [elementary_drop_last v k]
    change (elementary w (k+1)+v (Fin.last n)*elementary w k)/elementary w k=_
    rw [add_div,mul_div_assoc,div_self pos.ne',mul_one]
  unfold y
  simp only [mul_div_assoc]
  change ((k:ℝ)+1)*(elementary v (k+1)/elementary v k)≤
    ((k:ℝ)+1)*(elementary w (k+1)/elementary w k)+((k:ℝ)+1)*v (Fin.last n)
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left up (by positivity)

theorem appended_mean_upper_many {r k : ℕ} (hk : 0<k) (fit : k<r)
    (a : ℕ) (v : Fin (r+a)→ℝ) (vp : ∀i,0<v i) :
    y v k≤y (fun i : Fin r=>v (i.castAdd a)) k+
      ((k:ℝ)+1)*(∑i : Fin a,v (i.natAdd r)) := by
  induction a with
  | zero =>
    simp only [Finset.univ_eq_empty,Finset.sum_empty,mul_zero,add_zero]
    rfl
  | succ a ih =>
    let w (i : Fin (r+a)) := v i.castSucc
    have a0 := appended_mean_upper hk (show k<r+a by omega) v vp
    have e := ih w (fun i=>vp _)
    calc
      _ ≤ y w k+((k:ℝ)+1)*v (Fin.last (r+a)) := a0
      _ ≤ y (fun i : Fin r=>w (i.castAdd a)) k+
          ((k:ℝ)+1)*(∑i : Fin a,w (i.natAdd r))+
          ((k:ℝ)+1)*v (Fin.last (r+a)) := add_le_add_left e _
      _ = _ := by
        rw [add_assoc,←mul_add,Fin.sum_univ_castSucc]
        have pref (i : Fin r) : (i.castAdd a).castSucc=i.castAdd (a+1) := Fin.ext rfl
        have suf (i : Fin a) : (i.natAdd r).castSucc=i.castSucc.natAdd r := Fin.ext rfl
        have last : (Fin.last a).natAdd r=Fin.last (r+a) := Fin.ext (by simp)
        simp only [w,pref,suf,last]

#print axioms appended_mean_upper
#print axioms appended_mean_upper_many
end
end VolumePaper.MultiEnd
