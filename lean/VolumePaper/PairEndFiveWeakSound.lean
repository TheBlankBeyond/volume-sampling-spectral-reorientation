import VolumePaper.PairEndFiveWeakEnclosures

namespace VolumePaper.PairEnd.FiveWeak
open Matrix Finset VolumePaper.Model VolumePaper.PairEnd.Cover
open scoped BigOperators Classical
noncomputable section

def gamma (p : State) (q det h : ℝ) :=
  (1+p.z+p.A)*(h*(1+p.z)+(1-h)*q)-(1+h)*det

/-- A checked rectangle protects every omitted group and every head ratio
in [0,1] with the same prescribed weak axis. -/
theorem checked_weak_axis (W : Leaf) (p : State) (a : Holds W.A p.A) (b : Holds W.B p.B)
    (cert : good W=true) :
    0<variance p.s (direction W) ∧ ∀l (Q : Square 2),Q.PosSemidef → Q.trace=1+p.z →
      Q 1 1=weakDiagonal p.s p.T (direction W) p.A l → Q.det=minorValue p.s p.T p.A l →
      ∀h : ℝ,0≤h → h≤1 → gamma p (Q 1 1) Q.det h≤fixed p+(1+h)*saving p := by
  unfold good at cert
  obtain ⟨zp,low,high,pos,var,checks⟩ := of_decide_eq_true cert
  have z := p.z_hold W a b zp low high
  have s := p.weight_hold W a b z pos
  have vpos : 0<variance p.s (direction W) := by
    apply lt_of_lt_of_le _ (p.var_hold W s).1
    exact div_pos (by exact_mod_cast var) (by norm_num [S])
  refine ⟨vpos,?_⟩
  intro l Q qp tr diag det h h0 h1
  have holdEta : Holds (addI oneI W.Z) (1+p.z) := by
    simpa only [Int.cast_one] using (holds_const 1).add z
  have eA := holdEta.add a
  have d : Holds (determinantI W l) Q.det := by
    rw [det]
    exact p.determinant_hold W a b s (fun i => (pos i).2.2) l
  have w : Holds (diagonalI W l) (Q 1 1) := by
    rw [diag]
    exact p.diagonal_hold W a b s var l
  have f := p.fixed_hold W z
  have sv := p.saving_hold W a b
  have endpoint (k : Bool) : let kk : ℝ := if k then 1 else 0
      gamma p (Q 1 1) Q.det kk≤fixed p+(1+kk)*saving p := by
    have check := checks l k
    unfold endpointPass at check
    have bound := val_mono (of_decide_eq_true check)
    let kk : ℝ := if k then 1 else 0
    change gamma p (Q 1 1) Q.det kk≤fixed p+(1+kk)*saving p
    have floor : Cover.val (addI (fixedI W) (mulNatI (if k then 2 else 1) (savingI W))).lo≤fixed p+(1+kk)*saving p := by
      cases k
      · simpa only [kk,Bool.false_eq_true,if_false,zero_add,add_zero,one_mul,Nat.cast_one] using (f.add (sv.mulNat 1)).1
      · convert (f.add (sv.mulNat 2)).1 using 1 <;> norm_num [kk]
    apply le_trans _ (bound.trans floor)
    by_cases co : W.coarse=true
    · simp only [gammaI,co,if_true]
      apply le_trans _ (eA.mul holdEta).2
      have inner : Q 1 1≤1+p.z := by
        rw [←tr,Matrix.trace_fin_two]
        linarith only [qp.diag_nonneg (i:=0)]
      have fac : 0≤1+p.z+p.A := by linarith only [p.zp,p.ap]
      have dn := qp.det_nonneg
      cases k <;> simp [gamma,kk] <;> nlinarith only [dn,mul_le_mul_of_nonneg_left inner fac]
    · simp only [gammaI,co,if_false]
      cases k
      · simpa [gamma,kk] using ((eA.mul w).sub (d.mulNat 1)).2
      · simpa [gamma,kk,show (1:ℝ)+1=2 by norm_num] using ((eA.mul holdEta).sub (d.mulNat 2)).2
  have E₀ := endpoint false
  have E₁ := endpoint true
  norm_num [gamma] at E₀ E₁
  dsimp [gamma]
  nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr E₀),mul_nonneg h0 (sub_nonneg.mpr E₁)]

end
end VolumePaper.PairEnd.FiveWeak
