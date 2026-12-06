import VolumePaper.PairEndFiveWeakBoxes

namespace VolumePaper.PairEnd.FiveWeak
open Finset VolumePaper.PairEnd.Cover
open scoped BigOperators Classical
noncomputable section

structure State where
  A : ℝ
  B : ℝ
  F : ℝ
  z : ℝ
  s : Fin 3→ℝ
  ap : 0<A
  bp : 0<B
  fp : 0<F
  order : F≤B ∧ B≤A
  total : A+B+F=1
  zp : 0<z
  floor : starZ≤z
  cap : z≤(1+2*A)/3
  root : ∑i : Fin 3,(A+(![B,F,0]:Fin 3→ℝ) i)/(z+2*(A+(![B,F,0]:Fin 3→ℝ) i))=1
  pos : ∀i,0<s i
  norm : ∑i,s i=1
  equalize : ∀i,(∑j,(A+(![B,F,0]:Fin 3→ℝ) j)*s j)/s i=z+2*(A+(![B,F,0]:Fin 3→ℝ) i)

def State.T (p : State) : Fin 3→ℝ := ![p.B,p.F,0]
def State.Y (p : State) (i : Fin 3) := p.A+p.T i
def State.den (p : State) (i : Fin 3) := p.z+2*p.Y i
def State.u (p : State) := (1-(p.A^2+p.B^2+p.F^2))/2

theorem State.tail_hold (p : State) (W : Leaf) (a : Holds W.A p.A) (b : Holds W.B p.B) :
    ∀i,Holds (tailI W i) (p.T i) := by
  intro i;fin_cases i
  · exact b
  · have f : 1-p.A-p.B=p.F := by linarith only [p.total]
    have inside := ((holds_const 1).sub a).sub b
    norm_num only [Int.cast_one] at inside
    rw [f] at inside
    exact inside.inter ⟨by simpa only [val_zero] using p.fp.le,p.order.1.trans b.2⟩
  · exact_mod_cast holds_const 0

theorem State.den_pos (p : State) (i : Fin 3) : 0<p.den i := by
  have ti : 0≤p.T i := by fin_cases i <;> first | exact p.bp.le | exact p.fp.le | exact le_rfl
  dsimp [State.den,State.Y]
  linarith only [p.ap,p.zp,ti]

theorem State.cubic (p : State) : p.z^2*(p.z+1+2*p.A)=4*(p.Y 0*p.Y 1*p.Y 2) := by
  have H := p.root
  change (∑i,p.Y i/p.den i)=1 at H
  rw [Fin.sum_univ_three] at H
  field_simp [(p.den_pos 0).ne',(p.den_pos 1).ne',(p.den_pos 2).ne'] at H
  have mass : p.Y 0+p.Y 1+p.Y 2=1+2*p.A := by
    change (p.A+p.B)+(p.A+p.F)+(p.A+0)=_
    linarith only [p.total]
  dsimp only [State.den] at H
  linear_combination -H - p.z^2*mass

theorem State.ratio (p : State) (i : Fin 3) :
    p.s i=(1+p.den i*(p.den (i.succAbove 0))⁻¹+p.den i*(p.den (i.succAbove 1))⁻¹)⁻¹ := by
  let j := i.succAbove 0
  let k := i.succAbove 1
  have factor (l : Fin 3) : (∑t,p.Y t*p.s t)=p.den l*p.s l :=
    (div_eq_iff (p.pos l).ne').mp (p.equalize l)
  have changeRatio (l : Fin 3) : p.den i*(p.den l)⁻¹*p.s i=p.s l := by
    rw [mul_right_comm,←factor, factor l]
    field_simp [(p.den_pos l).ne']
  have norm := p.norm
  rw [Fin.sum_univ_succAbove _ i,Fin.sum_univ_two] at norm
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm,add_mul,add_mul,one_mul,changeRatio,changeRatio]
  linarith only [norm]

theorem val_mono {a b : ℤ} (h : a≤b) : Cover.val a≤Cover.val b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num [S])

theorem State.z_hold (p : State) (W : Leaf) (a : Holds W.A p.A) (b : Holds W.B p.B)
    (zp : 0≤W.Z.hi) (low : W.Z.lo≤starI.lo ∨ (cubicI W W.Z.lo).hi≤0)
    (high : (divNatI (addI oneI (mulNatI 2 W.A)) 3).hi≤W.Z.hi ∨ 0≤(cubicI W W.Z.hi).lo) :
    Holds W.Z p.z := by
  have t := p.tail_hold W a b
  have y i : Holds (loadI W i) (p.Y i) := a.add (t i)
  let poly x := x^2*(x+1+2*p.A)
  have encl (x : ℤ) : Holds (cubicI W x) (poly (Cover.val x)-4*(p.Y 0*p.Y 1*p.Y 2)) := by
    have X : Holds (⟨x,x⟩:I) (Cover.val x) := ⟨le_rfl,le_rfl⟩
    simpa only [poly,Int.cast_one,Nat.cast_ofNat,Int.cast_ofNat] using ((square_holds X).mul ((X.add (holds_const 1)).add (a.mulNat 2))).sub
      (((y 0).mul (y 1)).mul (y 2) |>.mulNat 4)
  have eql : poly p.z=4*(p.Y 0*p.Y 1*p.Y 2) := p.cubic
  have mono (x t : ℝ) (xn : 0≤x) (xt : x<t) : poly x<poly t := by
    dsimp [poly]
    have up : x+1+2*p.A<t+1+2*p.A := by linarith only [xt]
    have pos : 0<x+1+2*p.A := by linarith only [xn,p.ap]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos ((sq_lt_sq₀ xn (xn.trans xt.le)).mpr xt) up.le
      (sq_nonneg _) (pos.trans up)
  constructor
  · rcases low with h|h
    · exact (val_mono h).trans (star_holds.1.trans p.floor)
    · by_contra! H
      have large := mono _ _ p.zp.le H
      have E := (encl _).2.trans (val_mono h)
      rw [val_zero] at E
      linarith only [E,large,eql]
  · rcases high with h|h
    · apply p.cap.trans
      apply le_trans _ (val_mono h)
      simpa only [Int.cast_one,Nat.cast_ofNat] using (((holds_const 1).add (a.mulNat 2)).divNat (q:=3) (by decide)).2
    · by_contra! H
      have n : 0≤Cover.val W.Z.hi := by simpa only [val_zero] using val_mono zp
      have large := mono _ _ n H
      have E := (val_mono h).trans (encl _).1
      rw [val_zero] at E
      linarith only [E,large,eql]

end
end VolumePaper.PairEnd.FiveWeak
