import VolumePaper.MatchedMeanScale

namespace VolumePaper.MatchedRay
open Polynomial

theorem mean_at_zero (k d : ℕ) : (meanPolynomial k d).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,meanPolynomial,hasseDeriv_coeff,zero_add,
    Nat.choose_self,Nat.cast_one,one_mul,fullPolynomial,coeff_X_pow_mul']
  simp [Polynomial.coeff_zero_eq_eval_zero]

private theorem mean_derivative_at_zero (k d : ℕ) :
    (meanPolynomial k d).derivative.eval 0 = (d:ℝ)*(k+1) := by
  have H := congrArg (Polynomial.eval 0) (mean_polynomial_ode k d)
  simpa only [eval_add,eval_mul,eval_X,eval_one,eval_C,zero_mul, mul_zero,
    add_zero,zero_add,one_mul,mean_at_zero,mul_one] using H

private theorem multiset_sum_comparison (x : Multiset ℝ) (f g : ℝ → ℝ)
    (h : ∀ q ∈ x, f q ≤ g q) : (x.map f).sum ≤ (x.map g).sum := by
  induction x using Multiset.induction_on with
  | empty => simp
  | cons a x ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons]
    exact add_le_add (h a (Multiset.mem_cons_self _ _))
      (ih (fun b hb => h b (Multiset.mem_cons_of_mem hb)))

theorem matched_mean_le_rank_div (k d : ℕ) {t : ℝ} (ht : 0<t) :
    (meanPolynomial k d).derivative.eval t / (meanPolynomial k d).eval t ≤ (d:ℝ)/t := by
  let P := meanPolynomial k d
  have hroot : ∀ r ∈ P.roots, r≤0 := by
    intro r hr
    by_contra! h
    exact (mean_positive (k := k) (d := d) h).ne' (isRoot_of_mem_roots hr)
  have hcount : P.roots.card ≤ d := by
    apply (Polynomial.card_roots' P).trans
    unfold P meanPolynomial
    apply (natDegree_hasseDeriv_le _ _).trans
    have H : (fullPolynomial k d).natDegree≤k+d := by
      unfold fullPolynomial
      have h1 : ((X:ℝ[X])+1).natDegree=1 := by
        rw [← C_1, natDegree_X_add_C]
      exact natDegree_mul_le.trans (by simp [h1])
    omega
  change P.derivative.eval t/P.eval t≤_
  rw [(matched_mean_splits k d).eval_derivative_div_eval_of_ne_zero (mean_positive ht).ne']
  have hh := multiset_sum_comparison P.roots (fun r => 1/(t-r)) (fun _ => 1/t)
    (fun r hr => one_div_le_one_div_of_le ht (by linarith [hroot r hr]))
  have he : (P.roots.map (fun _ => 1/t)).sum = (P.roots.card:ℝ)/t := by
    rw [Multiset.map_const',Multiset.sum_replicate,nsmul_eq_mul,←mul_div_assoc,mul_one]
  rw [he] at hh
  exact hh.trans (div_le_div_of_nonneg_right (by exact_mod_cast hcount) ht.le)

theorem positive_fraction_monotone {x y t : ℝ} (hx : 0≤x) (hxy : x≤y) (ht : 0≤t) :
    x/(1+t*x) ≤ y/(1+t*y) := by
  have Hx : 0<1+t*x := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht hx)
  have Hy : 0<1+t*y := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (hx.trans hxy))
  exact (div_le_div_iff₀ Hx Hy).2 (by nlinarith only [hxy])

/-- A finite bound on the matched mean in terms of its value at zero,
derived from the strictly negative roots, with no asymptotic approximation. -/
theorem matched_mean_near_zero (k d : ℕ) {t : ℝ} (ht : 0<t) :
    let M := (d:ℝ)*(k+1)
    let Y := (meanPolynomial k d).derivative.eval t / (meanPolynomial k d).eval t
    M/(1+t*M) ≤ Y ∧ Y ≤ M := by
  let P := meanPolynomial k d
  let m := P.roots
  let M := (d:ℝ)*(k+1)
  let a (r : ℝ) := (-r)⁻¹
  have hroot : ∀ r ∈ m, r<0 := by
    intro r hr
    by_contra! hn
    have hv : 0<P.eval r := by
      rcases hn.eq_or_lt with rr | rr
      · subst r
        simp [P,mean_at_zero]
      · exact mean_positive rr
    exact hv.ne' (isRoot_of_mem_roots hr)
  have hap (r) (hr : r∈m) : 0<a r := inv_pos.mpr (neg_pos.mpr (hroot r hr))
  have Hneg : 0≤M := by dsimp [M]; positivity
  have hsum : (m.map a).sum=M := by
    have H := (matched_mean_splits k d).eval_derivative_div_eval_of_ne_zero
      (x := 0) (by simp [mean_at_zero])
    rw [mean_derivative_at_zero,mean_at_zero,div_one] at H
    simpa only [m,P,a,zero_sub,one_div] using H.symm
  have hle (r) (hr : r∈m) : a r≤M := by
    rw [←hsum]
    exact Multiset.single_le_sum (fun z hz => by
      obtain ⟨s,hsm,rfl⟩ := Multiset.mem_map.mp hz
      exact (hap s hsm).le) (a r) (Multiset.mem_map_of_mem _ hr)
  have hsumt : P.derivative.eval t / P.eval t = (m.map (fun r => a r/(1+t*a r))).sum := by
    rw [(matched_mean_splits k d).eval_derivative_div_eval_of_ne_zero (mean_positive ht).ne']
    congr 1
    apply Multiset.map_congr rfl
    intro r hr
    have hb := hroot r hr
    have hR : t-r≠0 := (show 0<t-r by linarith).ne'
    have hd : 1+t*(-r)⁻¹ ≠0 := (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg ht.le (inv_nonneg.mpr (by linarith)))).ne'
    dsimp [a]
    have hh : r + -t ≠ 0 := by linarith
    field_simp [hb.ne, hR, hd, hh]
    <;> ring
  change M/(1+t*M) ≤ P.derivative.eval t/P.eval t ∧ P.derivative.eval t/P.eval t≤M
  rw [hsumt]
  constructor
  · have H := multiset_sum_comparison m (fun r => a r/(1+t*M)) (fun r => a r/(1+t*a r))
      (fun r hr => div_le_div_of_nonneg_left (hap r hr).le
        (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht.le (hap r hr).le))
        (by linarith only [mul_le_mul_of_nonneg_left (hle r hr) ht.le]))
    simpa only [div_eq_mul_inv,Multiset.sum_map_mul_right,hsum] using H
  · rw [←hsum]
    exact multiset_sum_comparison m _ _ (fun r hr => (div_le_iff₀
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht.le (hap r hr).le))).2 (by
        nlinarith only [mul_nonneg ht.le (sq_nonneg (a r))]))

end VolumePaper.MatchedRay
