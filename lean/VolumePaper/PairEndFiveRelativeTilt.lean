import VolumePaper.PairEndFiveAnalyticTargets

namespace VolumePaper.PairEnd.FiveSpectral
noncomputable section

/-- The relative tilt gain has an exact endpoint minimum. Its reciprocal
shape is affine plus a nonnegative multiple of the reciprocal head. -/
theorem ratio_gain_endpoint {a b c Q U : ℝ} (ap : 0<a) (ab : a≤b) (bc : b≤c)
    (Q0 : 0≤Q) (U0 : 0≤U) :
    min (a/((a+Q)*(a+U))) (c/((c+Q)*(c+U))) ≤ b/((b+Q)*(b+U)) := by
  have bp : 0<b := ap.trans_le ab
  have cp : 0<c := bp.trans_le bc
  let f (x : ℝ) := x+Q+U+Q*U/x
  have D (x : ℝ) (xp : 0<x) : x/((x+Q)*(x+U))=(f x)⁻¹ := by
    dsimp [f]
    have p : 0<x+Q := add_pos_of_pos_of_nonneg xp Q0
    have u : 0<x+U := add_pos_of_pos_of_nonneg xp U0
    have z : x+Q+U+Q*U/x≠0 := by positivity
    field_simp [xp.ne',p.ne',u.ne',z] <;> ring
  have Fa : 0<f a := by dsimp [f]; positivity
  have Fc : 0<f c := by dsimp [f]; positivity
  have Fb : 0<f b := by dsimp [f]; positivity
  rw [D a ap,D b bp,D c cp]
  by_cases H : Q*U≤a*c
  · refine (min_le_right _ _).trans ?_
    apply inv_anti₀ Fb
    dsimp [f]
    have e : (c-b)*(b*c-Q*U) ≥ 0 := mul_nonneg (sub_nonneg.mpr bc)
      (sub_nonneg.mpr (H.trans (mul_le_mul_of_nonneg_right ab cp.le)))
    rw [←sub_nonneg]
    field_simp [bp.ne',cp.ne']
    nlinarith only [e]
  · refine (min_le_left _ _).trans ?_
    apply inv_anti₀ Fb
    dsimp [f]
    have e : (b-a)*(Q*U-a*b) ≥ 0 := mul_nonneg (sub_nonneg.mpr ab)
      (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left bc ap.le).trans (le_of_not_ge H)))
    rw [←sub_nonneg]
    field_simp [ap.ne',bp.ne']
    nlinarith only [e]

/-- Exact cancellation between the elementary symmetric mean and the
cross contribution in the relative tilt certificate. -/
theorem relative_tilt_gain {b Q U : ℝ} (bp : 0<b) (Q0 : 0≤Q) (U0 : 0≤U) :
    2*(b+Q*U)/(b+Q)=
      2*(b+U)/(b+1)*(1+(1-Q)*(1-U)*(b/((b+Q)*(b+U)))) := by
  have q : 0<b+Q := add_pos_of_pos_of_nonneg bp Q0
  have u : 0<b+U := add_pos_of_pos_of_nonneg bp U0
  have d : 0<b+1 := by positivity
  field_simp [q.ne',u.ne',d.ne'] <;> ring

theorem undo_five_surrogate (b Q u U T : ℝ) (bp : 0<b) (Q0 : 0≤Q) (Q1 : Q≤1)
    (u0 : 0≤u) (uU : u≤U) (h : T*((b+U)/(b+u))≤2*(b+Q*U)/(b+Q)) :
    T≤2*(b+Q*u)/(b+Q) := by
  have d := add_pos_of_pos_of_nonneg bp u0
  have d' := add_pos_of_pos_of_nonneg bp Q0
  have pos : 0<(b+U)/(b+u) := div_pos (by linarith) d
  apply (mul_le_mul_iff_left₀ pos).mp
  apply h.trans
  rw [div_mul_div_comm,div_le_div_iff₀ d' (mul_pos d' d)]
  nlinarith only [mul_nonneg d'.le (mul_nonneg bp.le
    (mul_nonneg (sub_nonneg.mpr Q1) (sub_nonneg.mpr uU)))]

theorem relative_gain_mono {a b c Q H U : ℝ}
    (ap : 0<a) (ab : a≤b) (bc : b≤c) (Q0 : 0≤Q) (QH : Q≤H) (H1 : H≤1)
    (U0 : 0≤U) (U1 : U≤1) :
    1+(1-H)*(1-U)*min (a/((a+H)*(a+U))) (c/((c+H)*(c+U))) ≤
      1+(1-Q)*(1-U)*(b/((b+Q)*(b+U))) := by
  have bp := ap.trans_le ab
  have H0 := Q0.trans QH
  have G := ratio_gain_endpoint ap ab bc H0 U0
  have e0 : 0≤b/((b+H)*(b+U)) := by positivity
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left G (mul_nonneg (sub_nonneg.mpr H1) (sub_nonneg.mpr U1))).trans
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_right (sub_le_sub_left QH 1) (sub_nonneg.mpr U1)
  · apply div_le_div_of_nonneg_left bp.le (by positivity)
    exact mul_le_mul_of_nonneg_right (add_le_add_right QH b) (by positivity)
  · exact e0
  · exact mul_nonneg (sub_nonneg.mpr (QH.trans H1)) (sub_nonneg.mpr U1)

theorem relative_choice_lower {b Q u U L A Y Z α : ℝ} (bp : 0<b)
    (Q0 : 0≤Q) (Q1 : Q≤1) (u0 : 0≤u) (uU : u≤U) (α0 : 0≤α) (Y0 : 0≤Y)
    (rel : Y*((b+U)/(b+u))≤3*((b+U)/(1+b))*A)
    (rising : 3*α*A≤2*(1+(1-Q)*(1-U)*(b/((b+Q)*(b+U)))))
    (kept : α*(3*((b+U)/(1+b))*A)≤L)
    (pay : min (2*(b+Q*u)/(b+Q)) L≤Z) :
    α*Y≤Z := by
  have U0 := u0.trans uU
  have bU : 0<b+U := by positivity
  have bu : 0<b+u := by positivity
  have d : 0<1+b := by positivity
  have g : 0<(b+U)/(1+b) := div_pos bU d
  have q := mul_le_mul_of_nonneg_left rel α0
  have q' : α*Y*((b+U)/(b+u))≤(b+U)/(1+b)*(3*α*A) := by
    convert q using 1 <;> ring
  have H := q'.trans (mul_le_mul_of_nonneg_left rising g.le)
  have H' : α*Y*((b+U)/(b+u))≤2*(b+Q*U)/(b+Q) := by
    rw [relative_tilt_gain bp Q0 U0]
    convert H using 1 <;> (try rw [add_comm b 1]) <;> ring
  have P := undo_five_surrogate b Q u U (α*Y) bp Q0 Q1 u0 uU H'
  have one : 1≤(b+U)/(b+u) := (one_le_div bu).mpr (add_le_add_right uU b)
  have y0 : α*Y≤α*(3*((b+U)/(1+b))*A) :=
    (le_mul_of_one_le_right (mul_nonneg α0 Y0) one).trans
      (by simpa only [mul_assoc] using q)
  exact (le_min P (y0.trans kept)).trans pay

#print axioms ratio_gain_endpoint
#print axioms relative_tilt_gain
#print axioms undo_five_surrogate
end
end VolumePaper.PairEnd.FiveSpectral
