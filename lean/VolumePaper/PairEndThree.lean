import VolumePaper.UniversalTheorem

namespace VolumePaper.PairEnd
open Filter Finset VolumePaper.Model
open scoped BigOperators

/-- The four positive bin loads give the lower and upper bounds on the
equalized finite-head correction from the defining root equation itself. -/
theorem four_load_root (Y : Fin 4 → ℝ) (A z : ℝ)
    (hY : ∀ i, 1/4 ≤ Y i ∧ Y i ≤ 1)
    (hA : 0 ≤ A) (hz : 0 < z) (hS : ∑ i, Y i = 1+3*A)
    (hroot : ∑ i, Y i/(z+2*Y i) = 1) :
    3/2+3*A/5 ≤ 1+z ∧ 1+z ≤ 3 := by
  have hp (i) : 0 < Y i := by linarith [(hY i).1]
  have stage (i) : 1/4 + (Y i-1/4)/5 ≤ Y i/(1/2+2*Y i) := by
    apply (le_div_iff₀ (by linarith [hp i])).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hY i).1) (sub_nonneg.mpr (hY i).2)]
  have hsum := sum_le_sum (s:=univ) (fun i _ => stage i)
  simp only [sum_add_distrib,← sum_div,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,hS] at hsum
  norm_num at hsum
  have hlow : 1/2 ≤ z := by
    by_contra! H
    have hlt := sum_lt_sum_of_nonempty (s:=(univ : Finset (Fin 4))) univ_nonempty
      (fun i _ => div_lt_div_of_pos_left (hp i) (by linarith [hp i]) (by linarith : z+2*Y i<1/2+2*Y i))
    linarith [hroot]
  have rate (i) : Y i/(1/2+2*Y i) - Y i/(z+2*Y i) ≤ (z-1/2)/4 := by
    have ht : 0 < 1/2 + 2*Y i := by linarith [hp i]
    have hu : 0 < z + 2*Y i := by linarith [hp i]
    have hv : 4*Y i ≤ (1/2+2*Y i)*(z+2*Y i) := by
      nlinarith only [sq_nonneg (2*Y i-1/2),mul_nonneg ht.le (sub_nonneg.mpr hlow)]
    rw [div_sub_div _ _ ht.ne' hu.ne',div_le_iff₀ (mul_pos ht hu)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlow) (sub_nonneg.mpr hv)]
  have hrate := sum_le_sum (s:=univ) (fun i _ => rate i)
  simp only [sum_sub_distrib,hroot,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hrate
  norm_num at hrate
  constructor
  · linarith
  · by_contra! H
    have hone (i) : Y i / (z+2*Y i) < 1/4 := by
      apply (div_lt_iff₀ (by linarith [hp i])).2
      linarith [(hY i).2]
    have hlt := sum_lt_sum_of_nonempty (s:=(univ : Finset (Fin 4))) univ_nonempty
      (fun i _ => hone i)
    rw [hroot] at hlt
    norm_num at hlt

/-- The full separated three-head scalar comparison. Its input floor is the
smallest-eigenvalue bound on the trace-correction matrix. -/
theorem three_head_correction {A b η : ℝ} (ha : 0≤A) (hA : A≤1) (hb : 14≤b)
    (hη : 3/2+3*A/5 ≤ η) (hη' : η≤3) :
    let g := max 0 (1/4-A)
    5/2 * ((b+1/2)/(b+1)) ≤
      1+η-((η-2*g)^2+2*g^2+A*η)/b := by
  let g := max 0 (1/4-A)
  let η₀ := 3/2+3*A/5
  change 5/2*((b+1/2)/(b+1)) ≤ 1+η-((η-2*g)^2+2*g^2+A*η)/b
  have hg : 0 ≤ g := le_max_left .. 
  have he : η₀ ≤ η := hη
  have hnum : (η₀-2*g)^2+2*g^2+A*η₀ ≤ 9/8+201/25*A := by
    by_cases ha' : A ≤ 1/4
    · rw [show g=1/4-A from max_eq_right (by linarith)]
      dsimp [η₀]
      nlinarith only [mul_nonneg ha (sub_nonneg.mpr ha')]
    · rw [show g=0 from max_eq_left (by linarith)]
      dsimp [η₀]
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge ha')) (sub_nonneg.mpr hA),ha']
  have hgrowth : η+η₀-4*g+A ≤ b := by linarith
  have hbase : 5/2-9/(8*b) ≤ 1+η-((η-2*g)^2+2*g^2+A*η)/b := by
    have hp : 0<b := by linarith
    field_simp [hp.ne']
    dsimp only [η₀] at hnum he hgrowth
    nlinarith only [hnum,mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hgrowth),
      mul_nonneg ha (sub_nonneg.mpr hb),ha]
  apply le_trans _ hbase
  have hp : 0<b := by linarith
  have hp' : 0<b+1 := by linarith
  field_simp [hp.ne',hp'.ne']
  linarith

end VolumePaper.PairEnd

