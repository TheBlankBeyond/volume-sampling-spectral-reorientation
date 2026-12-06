import VolumePaper.MultiEndGaussianDiffuseBudget
import VolumePaper.MultiEndWeightScreen
import VolumePaper.MultiEndReserveBudget

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

/-- The Gaussian physical placement controls the tail beyond a long
prefix at any prior cap L at least one by the budget and the prefix's weighted inclusion mass. -/
theorem adjustable_suffix_budget {k p t u h : ℕ} (ht : 4≤t) (up : 0<u)
    (sep : 7*t≤p) (fit : 2*t≤k) (hp : 0<h) (size : 3*Real.sqrt (2*t:ℕ)≤h)
    (v : Fin (k+(p+(3*t+u)))→ℝ) (vp : ∀j,0<v j) (hs : Antitone v)
    (norm : elementary v (k+1)=elementary v k) {L : ℝ} (one : 1≤L) :
    let W := tailWeight v
    let H := x v k
    let P := ∑j : Fin p,v ((j.castAdd (3*t+u)).natAdd k)/(1+v ((j.castAdd (3*t+u)).natAdd k))
    2*W≤p → 8*(2*L*W+H/L+h)≤t →
      (W-3*P)*(t:ℝ)≤8192*H*(2*L*W+h+2*(H/L)) := by
  classical
  let m := p+(3*t+u)
  let F (j : Fin m) := v (j.natAdd k)/(1+v (j.natAdd k))
  let W := tailWeight v
  let P := ∑i : Fin p,F (i.castAdd (3*t+u))
  let H := x v k
  change 2*W≤p → 8*(2*L*W+H/L+h)≤t → _
  intro room small
  have lp : 0<L := by linarith
  have hn : 0≤H := universal_x_nonnegative (Nat.le_add_right k _) v vp
  have fn (i : Fin m) : 0≤F i := div_nonneg (vp _).le (by linarith only [vp (i.natAdd k)])
  have wn : 0≤W := sum_nonneg fun i _ => fn i
  have pn : 0≤P := sum_nonneg fun i _ => fn _
  have ps : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have ts : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have hk : 0<k := by omega
  have hm : 0<m := by dsimp [m]; omega
  have comp : W=P+∑i : Fin (3*t+u),F (i.natAdd p) := by
    change (∑i : Fin (p+(3*t+u)),F i)=_
    rw [Fin.sum_univ_add]
  have pw : P≤W := by
    linarith only [comp,sum_nonneg (s:=univ) (fun (i : Fin (3*t+u)) _ => fn (i.natAdd p))]
  have ord : Antitone F := by
    intro i j le
    have o := hs (show i.natAdd k≤j.natAdd k by change k+i.val≤k+j.val; omega)
    apply (div_le_div_iff₀ (by linarith only [vp (j.natAdd k)]) (by linarith only [vp (i.natAdd k)])).mpr
    linarith only [o]
  let cap := 2*P/(p:ℝ)
  have atom (j : Fin (3*t+u)) : v ((j.natAdd p).natAdd k)≤cap := by
    have hi (i : Fin p) : F (j.natAdd p)≤F (i.castAdd (3*t+u)) :=
      ord (show i.castAdd (3*t+u)≤j.natAdd p by change i.val≤p+j.val; have := i.isLt; omega)
    have low := sum_le_sum (s:=univ) (fun i _ => hi i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at low
    change p*F (j.natAdd p)≤P at low
    let z := v ((j.natAdd p).natAdd k)
    have zp : 0<z := vp _
    have half : 2*F (j.natAdd p)≤1 := by
      apply le_of_mul_le_mul_left (a:=(p:ℝ)) _ ps
      linarith only [low,pw,room]
    change 2*(z/(1+z))≤1 at half
    rw [←mul_div_assoc,div_le_one (by positivity)] at half
    have zz : z≤2*(z/(1+z)) := by
      rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right (show z≤1 by linarith only [half]) zp.le]
    apply (le_div_iff₀ ps).mpr
    have ans := mul_le_mul_of_nonneg_right zz ps.le
    change p*(z/(1+z))≤P at low
    linarith only [ans,low]
  have waste : (((3*t:ℕ):ℝ)+(4*t:ℕ))*cap≤2*P := by
    dsimp only [cap]
    rw [←mul_div_assoc,div_le_iff₀ ps]
    have s : 7*(t:ℝ)≤p := by exact_mod_cast sep
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right s pn]
  have suffix : W-P≤∑i : Fin (3*t+u),v ((i.natAdd p).natAdd k) := by
    have a := sum_le_sum (s:=univ) (fun (i : Fin (3*t+u)) _ =>
      div_le_self (vp ((i.natAdd p).natAdd k)).le (show 1≤1+v ((i.natAdd p).natAdd k) by linarith only [vp ((i.natAdd p).natAdd k)]))
    change (∑i : Fin (3*t+u),F (i.natAdd p))≤_ at a
    linarith only [a,comp]
  have hl : 0≤H/L := div_nonneg hn lp.le
  have rnon : 0≤8192*H*(2*L*W+h+2*(H/L)) := by positivity
  change (W-3*P)*(t:ℝ)≤8192*H*(2*L*W+h+2*(H/L))
  by_cases substantial : 0<W-3*P
  · let η := (W-3*P)/(4*t:ℕ)
    have four : 0<((4*t:ℕ):ℝ) := by positivity
    have np : 0<η := div_pos substantial four
    let w (j : Fin k) := v (j.castAdd m)/L
    let l := (univ.filter (fun i => w i<1)).card
    have head := normalized_exclusion_budget hk hm v vp norm
    change (∑i : Fin k,1/(1+v (i.castAdd m)))≤W at head
    have scaled (i : Fin k) : 1/(1+w i)≤L*(1/(1+v (i.castAdd m))) := by
      have pr := vp (i.castAdd m)
      have id : 1/(1+w i)=L/(L+v (i.castAdd m)) := by dsimp only [w]; field_simp
      rw [id,←mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_left lp.le (by positivity) (by linarith only [one])
    have upper := sum_le_sum (s:=univ) (fun i _ => scaled i)
    rw [←mul_sum] at upper
    have budget := upper.trans (mul_le_mul_of_nonneg_left head lp.le)
    have order : Antitone w := fun _ _ le => div_le_div_of_nonneg_right (hs le) lp.le
    have ll := (head_budget_consequences w (fun _ => div_pos (vp _) lp) order).1.trans
      (mul_le_mul_of_nonneg_left budget (by norm_num))
    change (l:ℝ)≤2*(L*W) at ll
    have lw : 0≤L*W := mul_nonneg lp.le wn
    have lt : l≤t := by exact_mod_cast (show (l:ℝ)≤t by linarith only [ll,small,lw,hl,(Nat.cast_nonneg h : (0:ℝ)≤h)])
    have floor (j : Fin (k+m)) (before : j.val<k-l) : L≤v j := by
      let i : Fin k := ⟨j.val,by omega⟩
      simpa only [one_mul] using (le_div_iff₀ lp).mp (strong_before_weak_suffix w order i before)
    have needed : η≤((∑i : Fin (3*t+u),v ((i.natAdd p).natAdd k))-((3*t:ℕ)+(4*t:ℕ):ℝ)*cap)/(4*t:ℕ) :=
      div_le_div_of_nonneg_right (by linarith only [suffix,waste]) four.le
    have score := gaussian_ridged_diffuse_direct ht hp size (by omega : t+l≤k) up v vp hs
      lp np floor atom needed
    have applyscore := score (by change (l:ℝ)+H/L≤t; linarith only [ll,small,lw,hl,(Nat.cast_nonneg h : (0:ℝ)≤h)])
    simp only [←div_eq_mul_inv] at applyscore
    change ((t:ℝ)/128*η)*(((t:ℝ)-(l+H/L))/2-h-H/L)≤(7/2:ℝ)*H*((l:ℝ)+H/L+h+H/L) at applyscore
    have denom : t/4≤(((t:ℝ)-(l+H/L))/2-h-H/L) := by
      linarith only [ll,small,lw,hl,(Nat.cast_nonneg h : (0:ℝ)≤h)]
    have lhs := mul_le_mul_of_nonneg_left denom (show 0≤(t:ℝ)/128*η by positivity)
    have rhs := mul_le_mul_of_nonneg_left (show (l:ℝ)+H/L+h+H/L≤2*L*W+h+2*(H/L) by linarith only [ll])
      (show 0≤(7/2:ℝ)*H by positivity)
    have chain := lhs.trans (applyscore.trans rhs)
    have e : (t:ℝ)/128*η*((t:ℝ)/4)=(W-3*P)*t/2048 := by
      dsimp only [η]
      push_cast
      field_simp <;> ring
    rw [e] at chain
    nlinarith only [chain,mul_nonneg hn (show 0≤2*L*W+h+2*(H/L) by positivity)]
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt substantial) ts.le).trans rnon

#print axioms adjustable_suffix_budget
end VolumePaper.MultiEnd
