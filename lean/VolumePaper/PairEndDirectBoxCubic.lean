import VolumePaper.PairEndDirectBoxDomain
import VolumePaper.PairEndDirectRounded
import VolumePaper.PairEndDirectCubic

namespace VolumePaper.PairEnd.DirectCover
open Finset
open scoped BigOperators
noncomputable section

@[simp] theorem unit_int_multiple (k x : ℤ) : realUnit (k*x)=(k:ℝ)*realUnit x := by
  simp only [realUnit,Int.cast_mul,mul_div_assoc]

theorem rounded_group_floor (B : Box) (x : Point) (inx : inside B x) :
    let g := max 0 ((S-B.a1-2*B.j1)/3)
    0≤realUnit g ∧ realUnit g≤max 0 ((1-x.a-2*x.j)/3) := by
  dsimp only
  rw [realUnit_max,realUnit_zero]
  refine ⟨le_max_left _ _,max_le_max le_rfl ?_⟩
  have h := rounded_divisor_lower (S-B.a1-2*B.j1) (y:=3) (by decide)
  simp at h
  linarith only [h,(enclosed_real inx.2.2.1).2,(enclosed_real inx.2.2.2).2]

theorem cubic_witness_sound (B : Box) (x : Point) (inB : inside B x)
    (domain : boxDomain B) (g k : ℤ) (gp : 0≤realUnit g) (Y : Fin 3 → ℝ) (z : ℝ)
    (Ytot : (∑i,Y i)=1+2*x.a)
    (Ybox : ∀i,x.a+realUnit g≤Y i ∧ Y i≤min 1 (x.a+(1-x.a+2*x.j)/3))
    (zlow : 1/3≤z) (cubic : z^2*(z+1+2*x.a)=4*(Y 0*Y 1*Y 2))
    (ok : cubicPass B k g=true) : realUnit k≤z := by
  let lo := B.a0+g
  let hi := min S (B.a1+updiv (S-B.a0+2*B.j1) 3)
  let w := max (3*lo) (S+2*B.a0)
  let l := max lo (w-2*hi)
  let u := min hi (w-2*lo)
  let rem := w-l-u
  change decide (S/3≤k ∧ k≤S ∧ (k=S/3 ∨ mu (mu k k) (k+S+2*B.a1)≤4*md (md l u) rem))=true at ok
  obtain ⟨kl,ku,early|ineq⟩ := of_decide_eq_true ok
  · rw [early]
    exact (show realUnit (S/3)≤1/3 by norm_num [realUnit,S]).trans zlow
  have a0 := (enclosed_real inB.2.2.1).1
  have a1 := (enclosed_real inB.2.2.1).2
  have j1 := (enclosed_real inB.2.2.2).2
  have a0pos := realUnit_mono domain.2.2.2.2.1
  rw [realUnit_zero] at a0pos
  have kp : 0≤realUnit k := (realUnit_zero ▸ realUnit_mono ((show 0≤S/3 by decide).trans kl))
  have dec : realUnit lo=realUnit B.a0+realUnit g := realUnit_add _ _
  have lpos : 0≤realUnit lo := by rw [dec];linarith
  have Ylow (i) : realUnit lo≤Y i := by rw [dec];linarith only [(Ybox i).1,a0]
  have Yhigh (i) : Y i≤realUnit hi := by
    rw [show realUnit hi=min (realUnit S) (realUnit (B.a1+updiv (S-B.a0+2*B.j1) 3)) from realUnit_min _ _,
      realUnit_scale,realUnit_add]
    have cap := rounded_divisor_upper (S-B.a0+2*B.j1) (y:=3) (by decide)
    simp at cap
    have YY := (le_min_iff.mp (Ybox i).2)
    exact le_min YY.1 (by linarith only [YY.2,cap,a0,a1,j1])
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
    rw [cubic]
    nlinarith only [upperprod,un,pc,mul_nonneg (sq_nonneg (realUnit k)) (sub_nonneg.mpr a1)]
  by_contra! bad
  have zz : 0<z := by linarith only [zlow]
  have Ksq : z^2<(realUnit k)^2 := by nlinarith only [mul_pos (sub_pos.mpr bad) (add_pos_of_pos_of_nonneg zz kp)]
  have gt := mul_lt_mul_of_pos_right Ksq (show 0<z+1+2*x.a by linarith only [zz,a0pos,a0])
  nlinarith only [gt,fin,mul_nonneg (sq_nonneg (realUnit k)) (sub_nonneg.mpr bad.le)]

end
end VolumePaper.PairEnd.DirectCover
