import VolumePaper.PairEndDirectTwoCorrection

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- Finite-head loss bound for the rotated physical covariance, with
separate terms for the two unequal head eigenvalues. -/
theorem terminal_unequal_head_correction (Q : Square 2) (a b A g η : ℝ)
    (hb : 54≤b) (hab : b≤a) (a0 : 0≤A) (a1 : A≤7/100)
    (g0 : 79/300≤g) (g1 : g≤1/3)
    (e0 : 4/3≤η) (e1 : η≤69/50) (tr : Q.trace=η)
    (fl : (Q-g • 1).PosSemidef) (di : Q 1 1≤3*η/4-g/2) :
    let D : Square 2 := diagonal ![a,b]
    b*((D+Q)⁻¹*(Q*Q+A • Q)).trace≤26/25+(17/40)*(b/a) := by
  let D : Square 2 := diagonal ![a,b]
  let h := b/a
  let t := h*Q 0 0+Q 1 1
  let δ := Q.det
  have bp : 0<b := by linarith only [hb]
  have ap : 0<a := bp.trans_le hab
  have hp : 0≤h := div_nonneg bp.le ap.le
  have h1 : h≤1 := (div_le_one ap).mpr hab
  have gp : 0≤g := by linarith only [g0]
  have qp : Q.PosSemidef := by
    have ps : (g • (1:Square 2)).PosSemidef := by
      rw [show g • (1:Square 2)=diagonal (fun _ => g) by
        ext i j
        by_cases h : i=j <;> simp [Matrix.one_apply,diagonal_apply,h]]
      exact posSemidef_diagonal_iff.mpr (fun _ => gp)
    convert fl.add ps using 1 <;> simp
  have δ0 : 0≤δ := qp.det_nonneg
  have tp : 0≤t := add_nonneg (mul_nonneg hp (qp.diag_nonneg (i:=0))) (qp.diag_nonneg (i:=1))
  have t1 : t≤91/100+(12/25)*h := by
    have xs : Q 0 0+Q 1 1=η := by simpa only [trace_fin_two] using tr
    have cap1 : Q 1 1≤91/100 := by linarith only [di,e1,g0]
    have dec : t=h*η+(1-h)*Q 1 1 := by
      dsimp [t]; nlinarith only [congrArg (h*·) xs]
    rw [dec]
    nlinarith only [mul_le_mul_of_nonneg_left e1 hp,
      mul_le_mul_of_nonneg_left cap1 (sub_nonneg.mpr h1),hp]
  have δ1 : 7/25≤δ := by
    have flr := (two_head_floor_invariants Q g fl).2
    rw [tr] at flr
    have lo : g*(4/3-g)≤g*(η-g) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right e0 g) gp
    have gbound : (79/300:ℝ)*(4/3-79/300)≤g*(4/3-g) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr g0) (show 0≤(4/3:ℝ)-g-79/300 by linarith only [g1])]
    exact (by norm_num : (7:ℝ)/25≤(79/300)*(4/3-79/300)).trans (gbound.trans (lo.trans flr))
  let c := 1+h-(η+2*A)*h/b
  have c1 : 1+(97/100)*h≤c := by
    have comp : (η+2*A)/b≤3/100 := (div_le_iff₀ bp).mpr (by linarith only [e1,a1,hb])
    dsimp [c]
    rw [show (η+2*A)*h/b=((η+2*A)/b)*h by ring]
    nlinarith only [mul_le_mul_of_nonneg_right comp hp]
  have cp : 0≤c := by linarith only [c1,hp]
  have del := mul_le_mul c1 δ1 (by norm_num) cp
  have et : (η+A)*t≤(29/20)*(91/100+(12/25)*h) :=
    mul_le_mul (by linarith only [e1,a1]) t1 tp (by norm_num)
  let C := 1+t/b+δ/(a*b)
  have cDen : 1≤C := by
    dsimp [C]
    linarith only [div_nonneg tp bp.le,div_nonneg δ0 (mul_nonneg ap.le bp.le)]
  have cpDen : 0<C := by linarith only [cDen]
  have eq : b*((D+Q)⁻¹*(Q*Q+A • Q)).trace=((η+A)*t-c*δ)/C := by
    have f := two_head_correction_formula Q a b A ap bp qp
    change Q.trace-((D+Q)⁻¹*(Q*Q+A • Q)).trace=
      (a*b*Q.trace-A*(b*Q 0 0+a*Q 1 1)+(a+b-2*A)*δ)/(a*b+(b*Q 0 0+a*Q 1 1)+δ) at f
    rw [tr] at f
    rw [show ((D+Q)⁻¹*(Q*Q+A • Q)).trace=η-(a*b*η-A*(b*Q 0 0+a*Q 1 1)+(a+b-2*A)*δ)/
        (a*b+(b*Q 0 0+a*Q 1 1)+δ) by linarith only [f]]
    have dd : 0<a*b+(b*Q 0 0+a*Q 1 1)+δ := by
      linarith only [mul_pos ap bp,mul_nonneg bp.le (qp.diag_nonneg (i:=0)),
        mul_nonneg ap.le (qp.diag_nonneg (i:=1)),δ0]
    let F := a*b+(b*Q 0 0+a*Q 1 1)+δ
    change b*(η-(a*b*η-A*(b*Q 0 0+a*Q 1 1)+(a+b-2*A)*δ)/F)=((η+A)*t-c*δ)/C
    have FP : 0<F := dd
    have CF : C=F/(a*b) := by
      dsimp [C,F,t,h]
      field_simp [ap.ne',bp.ne']
    rw [CF]
    dsimp only [c,t,h]
    field_simp [ap.ne',bp.ne',FP.ne']
    dsimp [F]
    ring
  change b*((D+Q)⁻¹*(Q*Q+A • Q)).trace≤26/25+(17/40)*h
  rw [eq,div_le_iff₀ cpDen]
  have R0 : 0≤26/25+(17/40)*h := by linarith only [hp]
  have R := mul_le_mul_of_nonneg_left cDen R0
  nlinarith only [et,del,R,hp]

#print axioms terminal_unequal_head_correction
end
end VolumePaper.PairEnd
