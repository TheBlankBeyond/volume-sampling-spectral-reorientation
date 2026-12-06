import VolumePaper.PairEndTerminalHarmonic
import VolumePaper.PairEndDirectLarge

namespace VolumePaper.PairEnd
open Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

theorem exact_small_tail_square_budget (A η : ℝ) (ha : 0≤A) (ha1 : A≤1/3)
    (low : 4/3≤η) (upper : η≤4/3+2*A/3) :
    let g := 1/3-A
    (η-g)^2+g^2+A*η≤10/9+4*A+40*A^2/9 := by
  let g := 1/3-A
  have g1 : g≤1/3 := by dsimp [g]; linarith only [ha]
  have mono : (η-g)^2+g^2+A*η≤(4/3+2*A/3-g)^2+g^2+A*(4/3+2*A/3) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr upper) (show 0≤4/3+2*A/3+η-2*g+A by linarith)]
  refine mono.trans_eq ?_
  dsimp [g]
  ring

theorem terminal_pair_refined_gap {m : ℕ} (v : Fin (2+(m+1)) → ℝ) (vp : ∀i,0<v i)
    (order : Antitone v) (mass : ∑j : Fin (m+1),v (j.natAdd 2)=1)
    (hb : 21≤v ((Fin.last 1).castAdd (m+1))) (small : v ((0 : Fin (m+1)).natAdd 2)≤1/3) :
    let b := v ((Fin.last 1).castAdd (m+1))
    let A := v ((0 : Fin (m+1)).natAdd 2)
    A*(2/3*(1-A)-(4+40*A/9)/b)+(b-20)/(18*b*(b+1))≤x v 2-7/9*y v 2 := by
  let A := v ((0 : Fin (m+1)).natAdd 2)
  let b := v ((Fin.last 1).castAdd (m+1))
  have ap : 0<A := vp _
  have bp : 0<b := vp _
  have As : A≤1/3 := small
  have head (j : Fin 2) : b≤v (j.castAdd (m+1)) := order (by
    change j.val≤1; have := j.isLt; omega)
  have tail (j : Fin m) : v (j.succ.natAdd 2)≤A := order (by change 2+0≤2+(j.val+1); omega)
  obtain ⟨Y,z,range,total,spread,zp,root,lower⟩ := cyclic_direct_physical_floor (r:=2) (by decide)
    v vp order mass b A bp head ap.le tail le_rfl
  norm_num at range total lower
  have rootSharp := three_load_harmonic_sharp Y A z range spread ap.le zp total root
  obtain ⟨zL,zU⟩ := three_load_root Y A z range ap.le zp total root
  let g := 1/3-A
  have gr : max 0 ((1-A-2*A)/3)=g := by
    rw [max_eq_right (by linarith only [As] : 0≤(1-A-2*A)/3)]
    dsimp [g]
    ring
  rw [gr] at lower
  have num := exact_small_tail_square_budget A (1+z) ap.le As (by linarith only [zL,ap]) (by linarith only [zU])
  change (1+z-g)^2+g^2+A*(1+z)≤10/9+4*A+40*A^2/9 at num
  let N := 10/9+4*A+40*A^2/9
  have rep : 1+(1+z)-N/b≤b+(∑ i : Fin (m+1), if (2:ℕ) ≤ i.val then v (i.natAdd 2) else 0) := by
    have ss : 0 ≤ ∑ i : Fin (m+1), if (2:ℕ) ≤ i.val then v (i.natAdd 2) else 0 :=
      sum_nonneg (fun i _ => by split <;> first | exact (vp _).le | exact le_rfl)
    have loss : 0≤N/b := by dsimp [N]; positivity
    linarith only [zU,hb,As,ss,loss]
  have cross := sub_le_sub_left (div_le_div_of_nonneg_right num bp.le) (1+(1+z))
  have fix : 1+(1+z)-N/b≤x v 2 := by
    rcases lower with H|H
    · exact rep.trans H
    · change 1+(1+z)≤x v 2+((1+z-g)^2+g^2+A*(1+z))/b at H
      linarith only [cross,H]
  have mean := direct_normalized_mean (r:=1) v vp mass
  norm_num at mean
  change y v 2≤3*(b+1/2)/(b+1) at mean
  have goal : A*(2/3*(1-A)-(4+40*A/9)/b)+(b-20)/(18*b*(b+1))=
      7/3+2*A/3-2*A^2/3-N/b-7/9*(3*(b+1/2)/(b+1)) := by
    dsimp [N]
    field_simp [bp.ne',show b+1≠0 by linarith]
    ring
  change A*(2/3*(1-A)-(4+40*A/9)/b)+(b-20)/(18*b*(b+1))≤_
  rw [goal]
  linarith only [fix,rootSharp,mean]

theorem terminal_high_tail_physical {m : ℕ} (v : Fin (2+(m+1)) → ℝ) (vp : ∀i,0<v i)
    (order : Antitone v) (mass : ∑j : Fin (m+1),v (j.natAdd 2)=1)
    (hb : 54≤v ((Fin.last 1).castAdd (m+1))) (large : 7/100≤v ((0 : Fin (m+1)).natAdd 2)) :
    1/33<x v 2-7/9*y v 2 := by
  let b := v ((Fin.last 1).castAdd (m+1))
  let A := v ((0 : Fin (m+1)).natAdd 2)
  have bp : 0<b := vp _
  have Ab : 7/100≤A := large
  have b54 : 54≤b := hb
  have b21 : 21≤b := by linarith only [b54]
  have rem : 0<(b-20)/(18*b*(b+1)) := div_pos (by linarith only [b54]) (by positivity)
  by_cases hi : 1/5≤A
  · obtain ⟨rough,_,_⟩ := direct_large_pair_gap v vp order mass b21
    change (2/7-6/b)*A+(b-20)/(18*b*(b+1))≤_ at rough
    have less : 6/b≤1/9 := (div_le_iff₀ bp).mpr (by linarith only [b54])
    have step : (2/7-1/9)*(1/5)≤(2/7-6/b)*A :=
      mul_le_mul (by linarith only [less]) hi (by norm_num) (by linarith only [less])
    linarith only [rough,step,rem]
  · have lo : A≤1/5 := le_of_not_ge hi
    have bound := terminal_pair_refined_gap v vp order mass b21 (lo.trans (by norm_num))
    change A*(2/3*(1-A)-(4+40*A/9)/b)+(b-20)/(18*b*(b+1))≤_ at bound
    let G : ℝ := 2/3*(4/5)-(4+8/9)/54
    have cc : (4+40*A/9)/b≤(4+8/9)/54 := (div_le_iff₀ bp).mpr (by
      nlinarith only [lo,mul_le_mul_of_nonneg_left b54 (by norm_num : 0≤(4+8/9:ℝ)/54)])
    have q : G≤2/3*(1-A)-(4+40*A/9)/b := by dsimp [G]; linarith only [lo,cc]
    have Gp : 0≤G := by norm_num [G]
    have step := mul_le_mul Ab q Gp (by linarith only [Ab])
    norm_num [G] at step
    linarith only [bound,step,rem]

#print axioms terminal_pair_refined_gap
#print axioms terminal_high_tail_physical
end
end VolumePaper.PairEnd
