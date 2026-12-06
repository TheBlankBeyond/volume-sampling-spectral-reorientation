import VolumePaper.PairEndDirectTwoCorrection

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped Classical BigOperators
noncomputable section

def interpolationFraction (η A c t d : ℝ) := (η-A*t+c*d)/(1+t+d)

theorem determinant_change_parameters (η A c t T d D : ℝ) (ap : 0≤A) (ep : 0≤η)
    (guard : η≤c) (tp : 0≤t) (tt : t≤T) (dp : 0≤d) (dd : d≤D) :
    interpolationFraction η A c T d ≤ interpolationFraction η A c t D := by
  have Tp := tp.trans tt
  have Dp := dp.trans dd
  have cp := ep.trans guard
  apply le_trans (b:=interpolationFraction η A c t d)
  · apply (div_le_div_iff₀ (by positivity : 0<1+T+d) (by positivity : 0<1+t+d)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr tt)
      (add_nonneg (add_nonneg ep ap) (mul_nonneg (add_nonneg cp ap) dp))]
  · apply (div_le_div_iff₀ (by positivity : 0<1+t+d) (by positivity : 0<1+t+D)).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr dd)
      (add_nonneg (sub_nonneg.mpr guard) (mul_nonneg (add_nonneg cp ap) tp))]

def determinantT (h g η : ℝ) := (3+h)*η/4-(1-h)*g/2
def determinantNumerator (b h A g η : ℝ) := η-A*(determinantT h g η)/b+
  (b*(1+h)-2*A*h)*(g*(η-g))/(b*b)
def determinantDenominator (b h g η : ℝ) := 1+(determinantT h g η)/b+h*(g*(η-g))/(b*b)
def determinantMerit (b h A g η : ℝ) := determinantNumerator b h A g η/determinantDenominator b h g η

/-- After the common head rotation, the determinant merit applies with the
actual trace and any genuine lower bound on the least interpolation eigenvalue. -/
theorem rotated_two_head_comparison (Q : Square 2) (a b A g : ℝ)
    (bp : 0<b) (ba : b≤a) (Ap : 0≤A) (gp : 0≤g) (fl : (Q-g • 1).PosSemidef)
    (guard : Q.trace≤a+b-2*A) (rot : Q 1 1≤3*Q.trace/4-g/2) :
    let D : Square 2 := diagonal ![a,b]
    determinantMerit b (b/a) A g Q.trace≤Q.trace-((D+Q)⁻¹*(Q*Q+A • Q)).trace := by
  let h := b/a
  let η := Q.trace
  let c := a+b-2*A
  let δ := g*(η-g)
  let t := (h*Q 0 0+Q 1 1)/b
  have ap := bp.trans_le ba
  have hp : 0<h := div_pos bp ap
  have h1 : h≤1 := (div_le_one ap).mpr ba
  have qp : Q.PosSemidef := by convert fl.add (PosSemidef.one.smul gp) using 1 <;> abel
  obtain ⟨tg,dg⟩ := two_head_floor_invariants Q g fl
  have tr : Q 0 0+Q 1 1=η := Matrix.trace_fin_two Q |>.symm
  have ep : 0≤η := qp.trace_nonneg
  have dp : 0≤δ := mul_nonneg gp (by dsimp [η] at *;linarith only [tg,gp])
  have tp : 0≤t := div_nonneg (add_nonneg (mul_nonneg hp.le (qp.diag_nonneg (i:=0)))
    (qp.diag_nonneg (i:=1))) bp.le
  have rt : t≤determinantT h g η/b := by
    apply div_le_div_of_nonneg_right _ bp.le
    dsimp only [determinantT]
    change Q 1 1≤3*η/4-g/2 at rot
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr rot),
      congrArg (fun v : ℝ => h*v) tr]
  have pd := mul_pos ap bp
  have cmp := determinant_change_parameters η A c t (determinantT h g η/b) (δ/(a*b)) (Q.det/(a*b))
    Ap ep guard tp rt (div_nonneg dp pd.le) (div_le_div_of_nonneg_right dg pd.le)
  dsimp only
  rw [two_head_correction_formula Q a b A ap bp qp]
  apply le_trans _ (le_trans cmp ?_)
  · apply le_of_eq
    dsimp [determinantMerit,determinantNumerator,determinantDenominator,interpolationFraction,h,c,δ,η]
    congr 1 <;> field_simp <;> ring
  · apply le_of_eq
    dsimp [interpolationFraction,h,t,c,η]
    field_simp <;> ring

end
end VolumePaper.PairEnd
