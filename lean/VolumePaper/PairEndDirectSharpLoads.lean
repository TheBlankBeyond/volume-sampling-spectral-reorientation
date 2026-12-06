import VolumePaper.PairEndDirectLoads

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators
noncomputable section

/-- The three-bin interpolation gain has the sharp linear term, uniformly
over the individual bin masses. The quadratic error suffices for the
second-order physical spectral characterization. -/
theorem three_load_sharp_linear (Y : Fin 3 → ℝ) (A z : ℝ)
    (hY : ∀i,1/3≤Y i ∧ Y i≤1) (ha : 0≤A) (hz : 0<z) (mass : ∑i,Y i=1+2*A)
    (root : ∑i,Y i/(z+2*Y i)=1) : (1+2*A)/3-8*A^2≤z := by
  let u := (1+2*A)/3
  have Z := three_load_root Y A z hY ha hz mass root
  have lo : 1/3≤z := by linarith only [Z.1,ha]
  have hi : z≤u := Z.2
  have hp i : 0<z+2*Y i := by linarith [(hY i).1]
  have yupper (i) : Y i≤1/3+2*A := by
    have H := single_le_sum (s:=univ) (fun j _ => sub_nonneg.mpr (hY j).1) (mem_univ i)
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mass] at H
    norm_num at H
    linarith only [H]
  have cancel : (∑i,(Y i-z)/(z+2*Y i))=0 := by
    have eq i : (Y i-z)/(z+2*Y i)=3*(Y i/(z+2*Y i))-1 := by
      rw [div_eq_iff (hp i).ne',sub_mul,mul_assoc,div_mul_cancel₀ _ (hp i).ne']
      ring
    simp_rw [eq,sum_sub_distrib,←mul_sum,root]
    norm_num
  have term i : Y i-z≤(z+2*u)*((Y i-z)/(z+2*Y i))+8*A^2 := by
    have m1 : |Y i-z|≤2*A := abs_le.mpr ⟨by dsimp [u] at hi; linarith [(hY i).1],by linarith [yupper i]⟩
    have m2 : |Y i-u|≤2*A := abs_le.mpr ⟨by dsimp [u]; linarith [(hY i).1],by dsimp [u]; linarith [yupper i]⟩
    have prod := (le_abs_self ((Y i-z)*(Y i-u))).trans (by
      rw [abs_mul]; exact mul_le_mul m1 m2 (abs_nonneg _) (by positivity) : |(Y i-z)*(Y i-u)|≤(2*A)*(2*A))
    rw [←mul_div_assoc,div_add',le_div_iff₀ (hp i)]
    · nlinarith only [prod,mul_nonneg (sq_nonneg A) (show 0≤z+2*Y i-1 by linarith [(hY i).1])]
    · exact (hp i).ne'
  have all := sum_le_sum (s:=univ) (fun i _ => term i)
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,cancel,mul_zero,zero_add,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,mass] at all
  norm_num at all
  linarith

/-- Uniform squared-trace budget on the two-head branch. -/
theorem two_head_square_budget (A η : ℝ) (ha : 0≤A) (ha1 : A≤1)
    (low : 4/3≤η) (upper : η≤4/3+2*A/3) :
    let g := max 0 (1/3-A)
    (η-g)^2+g^2+A*η≤10/9+6*A := by
  let g := max 0 (1/3-A)
  have gp : 0≤g := le_max_left _ _
  have g1 : g≤1/3 := max_le (by norm_num) (by linarith)
  have mono : (η-g)^2+g^2+A*η≤(4/3+2*A/3-g)^2+g^2+A*(4/3+2*A/3) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr upper) (show 0≤4/3+2*A/3+η-2*g+A by linarith)]
  apply mono.trans
  by_cases small : A≤1/3
  · rw [show g=1/3-A from max_eq_right (by linarith)]
    nlinarith only [mul_nonneg ha (sub_nonneg.mpr small),ha]
  · rw [show g=0 from max_eq_left (by linarith)]
    nlinarith only [mul_nonneg (show 0≤A-1/3 by linarith) (sub_nonneg.mpr ha1),ha1,small]

end
end VolumePaper.PairEnd
