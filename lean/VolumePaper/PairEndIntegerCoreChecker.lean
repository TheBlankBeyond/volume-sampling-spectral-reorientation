import VolumePaper.PairEndIntegerCoreRows

namespace VolumePaper.PairEnd.FiveSpectral
open Matrix Finset

def integralCoreCorner (B : Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (loads : Fin 3→ℤ) (K : ℤ) : Bool :=
  decide ((∀j,0<columnSquareNorm T j) ∧
    (∀j k : Fin 3,j≠k → ∑i,T i j*T i k=0) ∧ (∀l,coreMinor T l≠0) ∧
    0<B.b.lo ∧ 0<B.h.hi ∧ B.h.hi≤S ∧ 0≤B.a.lo ∧ (∀k,0≤loads k) ∧ B.a.hi≤B.b.lo ∧
    (∀l : Fin 3,integralSign (integralCoreRow T l) B.b.lo B.h.hi B.a.lo B.a.hi
      (loads (l.succAbove 0)) (loads (l.succAbove 1)) K))

theorem integral_core_corner_sound (B : Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (loads : Fin 3→ℤ) (K : ℤ)
    (checked : integralCoreCorner B T loads K=true) :
    coreCheckCorner B T (fun k=>q (loads k)) K=true := by
  obtain ⟨cn,orth,minor,bp,hp,h1,ap,lp,ab,signs⟩ := of_decide_eq_true checked
  have sp : (0:ℚ)<S := by norm_num [S]
  have qpos {x : ℤ} (h : 0<x) : 0<q x := div_pos (by exact_mod_cast h) sp
  have qnon {x : ℤ} (h : 0≤x) : 0≤q x := div_nonneg (by exact_mod_cast h) sp.le
  have qle {y x : ℤ} (h : y≤x) : q y≤q x := div_le_div_of_nonneg_right (by exact_mod_cast h) sp.le
  apply decide_eq_true
  refine ⟨cn,orth,minor,qpos bp,qpos hp,(qle h1).trans_eq (div_self sp.ne'),qnon ap,(fun k=>qnon (lp k)),qle ab,?_⟩
  intro l
  let r := integralCoreRow T l
  let U := loads (l.succAbove 0)
  let V := loads (l.succAbove 1)
  let A := B.a.lo
  let b := B.b.lo
  let h := B.h.hi
  let I := B.a.hi
  let c := r.first A U V
  let e := r.second A U V
  let d := r.determinant A U V
  have rp : 0<r.n := mul_pos (cn 2) (sq_pos_of_ne_zero (minor l))
  have ds := (signs l).1
  have ms := (signs l).2
  change 0<r.n*b^2*S+b*(e*S+h*c)+h*d at ds
  change (K-S)*(r.n*b^2*S+b*(e*S+h*c)+h*d)≤(c+e)*b^2*S-I*b*(e*S+h*c)+(b*(S+h)-2*I*h)*d at ms
  have scalar := rational_sign (r.n:ℚ) (b:ℚ) (h:ℚ) (I:ℚ) (c:ℚ) (e:ℚ) (d:ℚ) (K:ℚ)
    (by exact_mod_cast rp) (by change (0:ℚ)<(B.h.hi:ℚ);exact_mod_cast hp) (by exact_mod_cast ds) (by exact_mod_cast ms)
  dsimp only [corePayRat]
  rw [integral_covariance T l B loads rp]
  exact scalar

end VolumePaper.PairEnd.FiveSpectral
