import VolumePaper.MultiEndSharpPlacedPrefix
import VolumePaper.MultiEndSharpSuffixClosure

namespace VolumePaper.MultiEnd
open Finset Matrix Real VolumePaper.Model
open scoped BigOperators

/-- In the normalized game, the forbidden large-k regime contradicts
the score of a physically constructed diffuse frame on this spectrum. -/
theorem sharp_normalized_selected_rank {k m : ℕ} (hk : 0<k) (hm : 0<m) (v : Fin (k+m)→ℝ)
    (vp : ∀i,0<v i) (hs : Antitone v) (norm : elementary v (k+1)=elementary v k) :
    (k:ℝ)<202500*(x v k)^2 := by
  by_contra! large
  let T := k/8
  have tk : 8*T≤k := by dsimp [T]; omega
  have H1 : 1≤x v k := by
    apply x_lower_of_orientation (by omega) v vp 1 (by simp [Orthogonal,Parseval])
    exact fun I hi => (normalized_mass_bounds hk hm v vp norm).1.trans (pca_tail_floor v vp hs 1 (by simp [Orthogonal,Parseval]) I hi)
  have Hr : 0<x v k := by linarith only [H1]
  have kb : 202500≤k := by
    exact_mod_cast (show (202500:ℝ)≤k by nlinarith only [large,H1,mul_le_mul_of_nonneg_left H1 Hr.le])
  have tH : 1600≤T := by dsimp only [T]; omega
  have fits : k≤9*T := by dsimp only [T]; omega
  have tm : T≤m := by
    by_contra! le
    have small := sharp_placed_prefix hk hm v vp hs norm large (by rfl : m≤m) (by omega)
    rw [extended_tail_total] at small
    have s1 := (normalized_mass_bounds hk hm v vp norm).1
    linarith only [small,s1]
  obtain ⟨d,dim⟩ : ∃d : ℕ,m=T+d := ⟨m-T,by omega⟩
  subst m
  let heads (i : Fin k) := v (i.castAdd (T+d))
  let tail (i : Fin (T+d)) := v (i.natAdd k)
  let S := ∑i,tail i
  let H := x v k
  let R := sqrt (H*S)
  let r := ⌈12100*H^2⌉₊
  let h := ⌈3*sqrt r⌉₊
  have S1 : 1≤S := (normalized_mass_bounds hk hm v vp norm).1
  have SH : S≤H := by
    apply x_lower_of_orientation (by omega) v vp 1 (by simp [Orthogonal,Parseval])
    exact fun I hi => pca_tail_floor v vp hs 1 (by simp [Orthogonal,Parseval]) I hi
  have sp : 0<S := by linarith only [S1]
  have hp : 0<H := Hr
  have rp : 0<R := sqrt_pos.mpr (mul_pos hp sp)
  have rs : R^2=H*S := sq_sqrt (mul_pos hp sp).le
  have RH : R≤H := by nlinarith only [rs,mul_le_mul_of_nonneg_left SH hp.le,rp,hp]
  have sqH : H≤H^2 := by nlinarith only [mul_le_mul_of_nonneg_left H1 hp.le]
  have lo : 12100*H^2≤r := Nat.le_ceil _
  have high : (r:ℝ)≤12101*H^2 := by
    have bound := Nat.ceil_lt_add_one (show 0≤12100*H^2 by positivity)
    change (r:ℝ)<12100*H^2+1 at bound
    nlinarith only [bound,H1,sqH]
  have rp' : 0<r := Nat.ceil_pos.mpr (by positivity)
  have hpos : 0<h := Nat.ceil_pos.mpr (by have := (show (0:ℝ)<r by exact_mod_cast rp'); positivity)
  have hlow : 3*sqrt (r:ℝ)≤h := Nat.le_ceil _
  have hu : (h:ℝ)≤3*sqrt r+1 := (Nat.ceil_lt_add_one (show 0≤3*sqrt (r:ℝ) by positivity)).le
  have trow : 256*R≤T := by
    have f : (k:ℝ)≤9*T := by exact_mod_cast fits
    change 202500*H^2≤k at large
    nlinarith only [large,RH,sqH,f,hp]
  let A := v ⟨k+T-1,by omega⟩
  have ap : 0<A := vp _
  have line := large_direct_quantile hk hm v vp hs norm large T tH trow tk tm
  have cap := direct_remaining_atom H1 S1 RH large fits high ap.le line
  have keep (j : Fin d) : v ((j.natAdd T).natAdd k)≤A := hs (by
    change k+T-1≤k+(T+j.val); omega)
  have rem : 82/100*S≤∑j : Fin d,v ((j.natAdd T).natAdd k) := by
    have small := sharp_placed_prefix hk hm v vp hs norm large (show T≤T+d by omega) tk
    have peq : (∑j∈range T,extendedTail tail j)=∑j : Fin T,tail (j.castAdd d) := by
      rw [←Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl (fun i _=>by simp only [extendedTail,dif_pos (by have := i.isLt; omega : i.val<T+d)]; rfl)
    have tot := Fin.sum_univ_add tail
    change (∑j∈range T,extendedTail tail j)≤18/100*S at small
    rw [peq] at small
    change S=(∑j : Fin T,tail (j.castAdd d))+∑j : Fin d,tail (j.natAdd T) at tot
    change 82/100*S≤∑j : Fin d,tail (j.natAdd T)
    linarith only [small,tot]
  have sort : Antitone heads := fun _ _ hij => hs (by exact hij)
  have hm0 := (normalized_mass_bounds hk hm v vp norm).2
  obtain ⟨l,_,weak,strong⟩ := sharp_head_cut heads (fun i=>vp _) sort (by positivity : 0<8*H) hm0
  have fit : r+l≤k := by
    change (l:ℝ)≤(1+8*H)*S at weak
    change 202500*H^2≤k at large
    exact_mod_cast (show (r:ℝ)+l≤k by nlinarith only [high,large,weak,mul_le_mul_of_nonneg_left SH hp.le,SH,sqH,sq_nonneg H])
  have head (j : Fin (k+(T+d))) (before : j.val<k-l) : 8*H≤v j :=
    strong (⟨j.val,by omega⟩ : Fin k) before
  exact sharp_suffix_closure v vp hs rfl H1 S1 SH lo high fit weak head hpos hlow hu rem ap.le keep cap

/-- The selected-rank term of Theorem 8.3, for every finite positive
spectrum and all direct/omission aspect ratios. -/
theorem physical_selected_rank_450 {k m : ℕ} (hk : 0<k) (hm : 0<m) (v : Fin (k+m)→ℝ) (vp : ∀j,0<v j) :
    sqrt k/(450*(k+1:ℝ))≤rho v k := by
  obtain ⟨w,wp,hs,norm,ratio⟩ := normalized_sorted_representative (by omega : k<k+m) v vp
  have game := sharp_normalized_selected_rank hk hm w wp hs norm
  have non := universal_x_nonnegative (Nat.le_add_right k m) w wp
  have root : sqrt (k:ℝ)≤450*x w k := (Real.sqrt_le_iff).mpr ⟨by positivity,by nlinarith only [game]⟩
  have ek := universal_elementary_positive (Nat.le_add_right k m) w wp
  have denom : y w k=(k+1:ℝ) := by simp [y,norm,ek.ne']
  rw [←ratio,rho,denom]
  apply (div_le_div_iff₀ (by positivity : 0<450*(k+1:ℝ)) (by positivity : 0<(k+1:ℝ))).mpr
  nlinarith only [mul_le_mul_of_nonneg_right root (by positivity : 0≤(k+1:ℝ))]

#print axioms physical_selected_rank_450
end VolumePaper.MultiEnd
