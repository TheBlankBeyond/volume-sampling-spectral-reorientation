import VolumePaper.MultiEndSharpLogBudget
import VolumePaper.MultiEndTailBudget

namespace VolumePaper.MultiEnd
open Real Finset
open scoped BigOperators

/-- Above a million omissions, the harmonic part of the thin prefix
estimate costs at most one fifth of the square-root scale. -/
theorem thin_log_bound {m : ℕ} (hm : 1000000≤m) : 1+log (m:ℝ)≤sqrt m/5 := by
  let y := sqrt (m:ℝ)
  let z := sqrt y
  have m0 : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have yp : 0<y := sqrt_pos.mpr m0
  have zp : 0<z := sqrt_pos.mpr yp
  have ys : y^2=m := sq_sqrt m0.le
  have zs : z^2=y := sq_sqrt yp.le
  have y1 : 1000≤y := (Real.le_sqrt (by norm_num) m0.le).mpr (by exact_mod_cast hm)
  have z2 : 20≤z := (Real.le_sqrt (by norm_num) yp.le).mpr (by linarith only [y1])
  have lg : log (m:ℝ)=4*log z := by rw [←ys,←zs,log_pow,log_pow]; ring
  change 1+log (m:ℝ)≤y/5
  nlinarith only [lg,log_le_sub_one_of_pos zp,mul_le_mul_of_nonneg_right z2 zp.le,zs]

/-- With the strong-head harmonic reserve, the direct calculation on all
thin-prefix quantiles contradicts the total tail mass. -/
theorem thin_sum_contradiction {m : ℕ} (hm : 1000000≤m) {q W S : ℝ}
    (qp : 0<q) (wp : 0<W) (S1 : 1≤S) (WS : W≤S)
    (qsmall : q≤1/900000) (area : q*W≤1/50000) (tiny : q*sqrt m≤1/999)
    (F : ℕ→ℝ) (sum : S=∑j∈range m,F j) (cap : ∀j<m,F j≤4*q*S)
    (late : ∀j<m,1600≤j+1 → 256*W≤(j+1:ℕ) →
      F j≤400*q/sqrt (j+1:ℕ)+250*q*W/(j+1:ℕ)) : False := by
  let N := 1600+⌈256*W⌉₊
  let C := 4*q*S
  have sp : 0<S := by linarith only [S1]
  have cc : 0≤C := by dsimp only [C]; positivity
  let T (j : ℕ) := (if j<N then C else 0)+400*q*(1/sqrt (j+1:ℕ))+250*q*W*(1/((j:ℝ)+1))
  have each (j : ℕ) (jm : j<m) : F j≤T j := by
    by_cases early : j<N
    · dsimp only [T]; rw [if_pos early]
      apply (cap j jm).trans
      change C≤C+400*q*(1/sqrt (j+1:ℕ))+250*q*W*(1/((j:ℝ)+1))
      linarith only [show 0≤400*q*(1/sqrt (j+1:ℕ)) by positivity, show 0≤250*q*W*(1/((j:ℝ)+1)) by positivity]
    · have ne : N≤j := by omega
      have ht : 1600≤j+1 := by dsimp only [N] at ne; omega
      have hr : 256*W≤(j+1:ℕ) := (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈256*W⌉₊≤j+1 by dsimp only [N] at ne; omega))
      simpa [T,early,div_eq_mul_inv] using late j jm ht hr
  have bound := sum_le_sum (s:=range m) (fun j jm=>each j (mem_range.mp jm))
  simp only [T,sum_add_distrib,←mul_sum,←sum] at bound
  have initial : (∑j∈range m,if j<N then C else 0)≤(N:ℝ)*C := by
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ cc
    exact_mod_cast (card_le_card (show (range m).filter (fun j=>j<N)⊆range N from
      fun j hj=>mem_range.mpr (mem_filter.mp hj).2)).trans_eq (card_range N)
  have next := Nat.ceil_lt_add_one (show 0≤256*W by positivity)
  have ncap : (N:ℝ)≤1601+256*W := by dsimp only [N]; push_cast; linarith only [next]
  have cost : (N:ℝ)*C≤3/100*S := by
    have cc' : (1601+256*W)*(4*q)≤3/100 := by nlinarith only [qsmall,area]
    exact (mul_le_mul_of_nonneg_right ncap cc).trans (by simpa [C,mul_assoc] using mul_le_mul_of_nonneg_right cc' sp.le)
  have m1 : 1≤(m:ℝ) := by exact_mod_cast (by omega : 1≤m)
  have root := mul_le_mul_of_nonneg_left (root_prefix_sum m) (show 0≤400*q by positivity)
  have harm := direct_harmonic_upper m
  rw [max_eq_left m1] at harm
  have last := mul_le_mul_of_nonneg_left (harm.trans (thin_log_bound hm)) (show 0≤250*q*W by positivity)
  have tail := mul_le_mul_of_nonneg_right tiny wp.le
  linarith only [bound,initial,cost,root,last,show 400*q*(2*sqrt m)≤(801/1000)*S by nlinarith only [tiny,S1],
    show 250*q*W*(sqrt m/5)≤(51/1000)*S by nlinarith only [tail,WS,sp],sp]

#print axioms thin_sum_contradiction
end VolumePaper.MultiEnd
