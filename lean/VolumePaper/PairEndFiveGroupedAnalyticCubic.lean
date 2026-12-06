import VolumePaper.PairEndFiveGroupedAnalyticCheck

namespace VolumePaper.PairEnd.FiveGroupedAnalytic
open Finset DirectCover
open scoped BigOperators Classical
noncomputable section

theorem root_bound (B : DirectCover.Box) (x : Point) (inB : inside B x)
    (domain : boxDomain B) (k : ℤ) (Y : Fin 3→ℝ) (z : ℝ)
    (Ytot : (∑i,Y i)=1+2*x.a)
    (Ybox : ∀i,x.a≤Y i ∧ Y i≤min (min 1 (x.a+(1-x.a+2*x.j)/3)) (x.a+x.j))
    (zlow : FiveWeak.starZ≤z) (zc : z^2*(z+1+2*x.a)=4*(Y 0*Y 1*Y 2))
    (ok : cubic B k=true) : realUnit k≤z := by
  let lo := B.a0
  let hi := min (min S (B.a1+updiv (S-B.a0+2*B.j1) 3)) (B.a1+B.j1)
  let w := max (3*lo) (S+2*B.a0)
  let l := max lo (w-2*hi)
  let u := min hi (w-2*lo)
  let rem := w-l-u
  obtain ⟨kl,early|ineq⟩ := of_decide_eq_true ok
  · have small : realUnit 520517604≤FiveWeak.starZ := by
      apply le_trans _ FiveWeak.star_holds.1
      norm_num [realUnit,S,FiveWeak.starI,Cover.val,Cover.S]
    exact (realUnit_mono early).trans (small.trans zlow)
  change mu (mu k k) (k+S+2*B.a1)≤4*md (md l u) rem at ineq
  have a0 := (enclosed_real inB.2.2.1).1
  have a1 := (enclosed_real inB.2.2.1).2
  have j1 := (enclosed_real inB.2.2.2).2
  have a0pos := realUnit_mono domain.2.2.2.2.1
  rw [realUnit_zero] at a0pos
  have kp : 0≤realUnit k := (realUnit_zero ▸ realUnit_mono kl)
  have lpos : 0≤realUnit lo := a0pos
  have Ylow (i) : realUnit lo≤Y i := a0.trans (Ybox i).1
  have Yhigh (i) : Y i≤realUnit hi := by
    simp only [hi,realUnit_min,realUnit_scale,realUnit_add]
    have cap := rounded_divisor_upper (S-B.a0+2*B.j1) (y:=3) (by decide)
    simp at cap
    have h := (Ybox i).2
    have h1 := (le_min_iff.mp h).1
    have h2 := (le_min_iff.mp h).2
    refine le_min (le_min (le_min_iff.mp h1).1 ?_) ?_
    · linarith only [(le_min_iff.mp h1).2,cap,a0,a1,j1]
    · linarith only [h2,a1,j1]
  have wz : realUnit w=max (3*realUnit lo) (1+2*realUnit B.a0) := by simp [w]
  have ws : realUnit w≤∑i,Y i := by
    rw [wz]
    apply max_le
    · rw [Fin.sum_univ_three];linarith only [Ylow 0,Ylow 1,Ylow 2]
    · rw [Ytot];linarith only [a0]
  have lw : 3*realUnit lo≤realUnit w := by rw [wz];exact le_max_left _ _
  have ll : realUnit l=max (realUnit lo) (realUnit w-2*realUnit hi) := by simp [l]
  have uu : realUnit u=min (realUnit hi) (realUnit w-2*realUnit lo) := by simp [u]
  have rr : 0≤realUnit rem := by
    have hh := (Ylow 0).trans (Yhigh 0)
    simp only [rem,realUnit_sub,ll,uu]
    rcases le_total (realUnit w-2*realUnit hi) (realUnit lo) with cmp|cmp
    · rw [max_eq_left cmp];linarith only [min_le_right (realUnit hi) (realUnit w-2*realUnit lo),lpos]
    · rw [max_eq_right cmp];linarith only [min_le_left (realUnit hi) (realUnit w-2*realUnit lo),lpos,hh]
  have prod := three_load_product_floor Y (realUnit lo) (realUnit hi) (realUnit w) lpos Ylow Yhigh lw ws
  dsimp only at prod
  rw [←ll,←uu,←realUnit_sub,←realUnit_sub] at prod
  have lowprod := (rounded_product_lower (md l u) rem).trans (mul_le_mul_of_nonneg_right (rounded_product_lower l u) rr)
  have pc : realUnit (md (md l u) rem)≤Y 0*Y 1*Y 2 := lowprod.trans prod
  have den : 0≤realUnit (k+S+2*B.a1) := by simp;linarith only [kp,a0pos,a0,a1]
  have upperprod := (mul_le_mul_of_nonneg_right (rounded_product_upper k k) den).trans (rounded_product_upper (mu k k) (k+S+2*B.a1))
  have un := realUnit_mono ineq
  simp at un upperprod
  have fin : (realUnit k)^2*(realUnit k+1+2*x.a)≤z^2*(z+1+2*x.a) := by
    rw [zc]
    nlinarith only [upperprod,un,pc,mul_nonneg (sq_nonneg (realUnit k)) (sub_nonneg.mpr a1)]
  by_contra! bad
  have zz : 0<z := by have q := FiveWeak.star_holds.1;norm_num [FiveWeak.starI,Cover.val,Cover.S] at q;linarith only [q,zlow]
  have Ksq : z^2<(realUnit k)^2 := by nlinarith only [mul_pos (sub_pos.mpr bad) (add_pos_of_pos_of_nonneg zz kp)]
  have gt := mul_lt_mul_of_pos_right Ksq (show 0<z+1+2*x.a by linarith only [zz,a0pos,a0])
  nlinarith only [gt,fin,mul_nonneg (sq_nonneg (realUnit k)) (sub_nonneg.mpr bad.le)]

end
end VolumePaper.PairEnd.FiveGroupedAnalytic
