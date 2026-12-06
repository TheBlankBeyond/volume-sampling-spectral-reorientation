import VolumePaper.PairEndFiniteCompactCover
import VolumePaper.PairEndDirectBoxCubic
import VolumePaper.PairEndFiniteGroupMerits

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset
noncomputable section

theorem finite_group_floor (N : ℕ) (B : Box) (x : Point) (inx : inside B x) :
    let p : ℝ := ((N+1)/3:ℕ)
    0≤realUnit (binFloor N B) ∧ realUnit (binFloor N B)≤max (max 0 ((1-x.a-2*x.j)/3)) (1-x.a-2*p*x.j) := by
  have h := rounded_group_floor B x inx
  dsimp only [binFloor,realUnit_max] at *
  rw [realUnit_max]
  refine ⟨h.1.trans (le_max_left _ _),max_le_max h.2 ?_⟩
  simp only [realUnit_sub,realUnit_scale,unit_int_multiple]
  simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  have ap := (enclosed_real inx.2.2.1).2
  have j := (enclosed_real inx.2.2.2).2
  have p : (0:ℝ)≤((N+1)/3:ℕ) := by positivity
  nlinarith only [ap,mul_le_mul_of_nonneg_left j p]

theorem finite_cubic_sound (N : ℕ) (np : 0<N) (B : Box) (x : Point) (inB : inside B x)
    (domain : boxDomain B) (g k : ℤ) (gp : 0≤realUnit g) (Y : Fin 3 → ℝ) (z : ℝ)
    (Ytot : (∑i,Y i)=1+2*x.a)
    (Ybox : ∀i,x.a+realUnit g≤Y i ∧ Y i≤min 1 (x.a+min ((((N+1)/3:ℕ):ℝ)*x.j) ((1-x.a+2*x.j)/3)))
    (floor : 1/3+2/(3*(N:ℝ))≤z) (eq : z^2*(z+1+2*x.a)=4*(Y 0*Y 1*Y 2))
    (ok : cubic N B k g=true) : realUnit k≤z := by
  let lo := B.a0+g
  let hi := binTop N B
  let w := max (3*lo) (S+2*B.a0)
  let l := max lo (w-2*hi)
  let u := min hi (w-2*lo)
  let rem := w-l-u
  let p : ℝ := ((N+1)/3:ℕ)
  have nr : (0:ℝ)<N := by exact_mod_cast np
  have pp : 0≤p := by dsimp [p];positivity
  change decide (S/3≤k ∧ k≤S ∧ (k≤((N:ℤ)+2)*S/(3*N) ∨ mu (mu k k) (k+S+2*B.a1)≤4*md (md l u) rem))=true at ok
  obtain ⟨kl,_,early|ineq⟩ := of_decide_eq_true ok
  · have d := rounded_divisor_lower (((N:ℤ)+2)*S) (y:=3*N) (by omega)
    push_cast at d
    simp only [unit_int_multiple,realUnit_scale,mul_one,Int.cast_add,Int.cast_natCast,Int.cast_ofNat] at d
    apply (realUnit_mono early).trans (d.trans _)
    have form : ((N:ℝ)+2)/(3*N)=1/3+2/(3*N) := by field_simp [nr.ne']
    exact form ▸ floor
  have zlow : 1/3≤z := by
    have nz : (0:ℝ)≤2/(3*(N:ℝ)) := by positivity
    linarith only [floor,nz]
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
    dsimp only [hi,binTop]
    simp only [realUnit_min,realUnit_scale,realUnit_add,unit_int_multiple,Int.cast_natCast]
    have cap := rounded_divisor_upper (S-B.a0+2*B.j1) (y:=3) (by decide)
    simp at cap
    have YY := le_min_iff.mp (Ybox i).2
    have ul := min_le_left (p*x.j) ((1-x.a+2*x.j)/3)
    have ur := min_le_right (p*x.j) ((1-x.a+2*x.j)/3)
    refine le_min (le_min YY.1 ?_) ?_
    · linarith only [YY.2,ur,cap,a0,a1,j1]
    · linarith only [YY.2,ul,a1,mul_le_mul_of_nonneg_left j1 pp]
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
    rw [eq]
    nlinarith only [upperprod,un,pc,mul_nonneg (sq_nonneg (realUnit k)) (sub_nonneg.mpr a1)]
  by_contra! bad
  have zz : 0<z := by linarith only [zlow]
  have Ksq : z^2<(realUnit k)^2 := by nlinarith only [mul_pos (sub_pos.mpr bad) (add_pos_of_pos_of_nonneg zz kp)]
  have gt := mul_lt_mul_of_pos_right Ksq (show 0<z+1+2*x.a by linarith only [zz,a0pos,a0])
  nlinarith only [gt,fin,mul_nonneg (sq_nonneg (realUnit k)) (sub_nonneg.mpr bad.le)]

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact

