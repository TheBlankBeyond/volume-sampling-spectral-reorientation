import VolumePaper.PairEndFiveWeakState

namespace VolumePaper.PairEnd.FiveWeak
open Finset VolumePaper.PairEnd.Cover
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1200000

private theorem difference_square (W : Leaf) (i j : Fin 3) :
    Holds (constI ((W.dir i-W.dir j)^2)) ((direction W i-direction W j)^2) := by
  have eq : (((W.dir i-W.dir j)^2 : ℤ):ℝ)=(direction W i-direction W j)^2 := by
    unfold direction
    push_cast
    ring
  rw [←eq]
  exact holds_const _

theorem State.weight_hold (p : State) (W : Leaf) (a : Holds W.A p.A) (b : Holds W.B p.B)
    (z : Holds W.Z p.z) (pos : ∀i,0<(weightDen W i).lo ∧ 0<(ratioDen W i).lo ∧ 0<(weightI W i).lo) :
    ∀i,Holds (weightI W i) (p.s i) := by
  have t := p.tail_hold W a b
  have D i : Holds (weightDen W i) (p.den i) := z.add ((a.add (t i)).mulNat 2)
  intro i
  rw [p.ratio i]
  simpa only [weightI,ratioDen,Int.cast_one] using
    inv_holds (((holds_const 1).add ((D i).mul (inv_holds (D (i.succAbove 0)) (pos _).1))).add
      ((D i).mul (inv_holds (D (i.succAbove 1)) (pos _).1))) (pos i).2.1

theorem State.var_hold (p : State) (W : Leaf) (s : ∀i,Holds (weightI W i) (p.s i)) :
    Holds (varianceI W) (variance p.s (direction W)) := by
  have pair (i j : Fin 3) : Holds (mulI (mulI (weightI W i) (weightI W j)) (constI ((W.dir i-W.dir j)^2)))
      (p.s i*p.s j*(direction W i-direction W j)^2) := by
    exact ((s i).mul (s j)).mul (difference_square W i j)
  exact ((pair 0 1).add (pair 0 2)).add (pair 1 2)

theorem State.diagonal_hold (p : State) (W : Leaf) (a : Holds W.A p.A) (b : Holds W.B p.B)
    (s : ∀i,Holds (weightI W i) (p.s i)) (vp : 0<(varianceI W).lo) (l : Fin 3) :
    Holds (diagonalI W l) (weakDiagonal p.s p.T (direction W) p.A l) := by
  have t := p.tail_hold W a b
  have m : Holds (meanI W) (mean p.s (direction W)) :=
    sum3_holds (fun i => mulI (weightI W i) (constI (W.dir i)))
      (fun i => p.s i*direction W i) (fun i => (s i).mul (holds_const (W.dir i)))
  have v := inv_holds (p.var_hold W s) vp
  have e i : Holds (mulI (mulI (tailI W i) (weightI W i)) (constI ((W.dir i-W.dir l)^2)))
      (p.T i*p.s i*(direction W i-direction W l)^2) := by
    exact ((t i).mul (s i)).mul (difference_square W i l)
  unfold weakDiagonal
  rw [div_eq_mul_inv]
  exact ((a.mul (square_holds (m.sub (holds_const (W.dir l))))).add (sum3_holds _ _ e)).mul v

theorem State.determinant_hold (p : State) (W : Leaf) (a : Holds W.A p.A) (b : Holds W.B p.B)
    (s : ∀i,Holds (weightI W i) (p.s i)) (sp : ∀i,0<(weightI W i).lo) (l : Fin 3) :
    Holds (determinantI W l) (minorValue p.s p.T p.A l) := by
  have t := p.tail_hold W a b
  let i := l.succAbove 0
  let j := l.succAbove 1
  change Holds _ ((_+_)/_)
  rw [div_eq_mul_inv]
  exact (((t i).mul (t j)).add (a.mul (((s i).mul (t j)).add ((s j).mul (t i))))).mul (inv_holds (s l) (sp l))

theorem State.moment_hold (p : State) (W : Leaf) (a : Holds W.A p.A) (b : Holds W.B p.B) :
    Holds (tailMomentI W) p.u := by
  have F := p.tail_hold W a b 1
  change Holds _ p.F at F
  have base := ((holds_const 1).sub (((square_holds a).add (square_holds b)).add (square_holds F))).divNat (q:=2) (by decide)
  simp only [Int.cast_one,Nat.cast_ofNat] at base
  apply base.inter
  have h : p.u=p.A*p.B+p.A*p.F+p.B*p.F := by
    unfold State.u
    nlinarith only [congrArg (fun x : ℝ => x^2) p.total]
  constructor
  · change Cover.val 0≤p.u
    rw [val_zero,h]
    exact add_nonneg (add_nonneg (mul_nonneg p.ap.le p.bp.le) (mul_nonneg p.ap.le p.fp.le)) (mul_nonneg p.bp.le p.fp.le)
  · have cap : p.u≤1/3 := by
      unfold State.u
      nlinarith only [congrArg (fun x : ℝ => x^2) p.total,sq_nonneg (p.A-p.B),sq_nonneg (p.B-p.F),sq_nonneg (p.F-p.A)]
    exact cap.trans (by norm_num [Cover.val,S])

def saving (p : State) := (2+starZ)*(1-p.u)/(1+2/21+1/882)
def fixed (p : State) := 21*max 0 (p.z-starZ)

theorem State.saving_hold (p : State) (W : Leaf) (a : Holds W.A p.A) (b : Holds W.B p.B) :
    Holds (savingI W) (saving p) := by
  let den := addI (addI oneI (divNatI (constI 2) 21)) (divNatI oneI 882)
  have d : Holds den (1+2/21+1/882) := by
    simpa only [den,oneI,Int.cast_one,Int.cast_ofNat,Nat.cast_ofNat] using ((holds_const 1).add ((holds_const 2).divNat (q:=21) (by decide))).add
      ((holds_const 1).divNat (q:=882) (by decide))
  rw [saving,div_eq_mul_inv]
  simpa only [savingI,den,oneI,Int.cast_one,Int.cast_ofNat] using (((holds_const 2).add star_holds).mul ((holds_const 1).sub (p.moment_hold W a b))).mul
    (inv_holds d (by decide +kernel))

theorem State.fixed_hold (p : State) (W : Leaf) (z : Holds W.Z p.z) : Holds (fixedI W) (fixed p) :=
  by simpa only [fixedI,fixed,zeroI,Nat.cast_ofNat,Int.cast_zero] using ((holds_const 0).max (z.sub star_holds)).mulNat 21

end
end VolumePaper.PairEnd.FiveWeak
