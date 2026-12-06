import VolumePaper.PairSharpClassification

namespace VolumePaper.PairSharp
open VolumePaper.Model Matrix Finset
noncomputable section

private theorem padding_inequalities {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    F n t ≤ (2*t+2/n)/(t^2+t*(2/n)) ∧ F n t ≤ (2*t)/(t^2) := by
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold F
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    field_simp
    nlinarith [mul_pos hN ht,sq_nonneg ((n:ℝ)*t)]
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_pos hN (sq_pos_of_pos ht)]

/-- Appending zero rows preserves the lower bound of the sharp triangular
frame, including pairs with exactly one or with two zero rows. -/
theorem padded_lower (q d : ℕ) (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    F (3*q) t ≤ ridgeMaximum (3*q+d) 2 t := by
  let m := 3*q
  have hm : 2 ≤ m := by dsimp [m]; omega
  obtain ⟨U,hU,hh⟩ := maximizing_frame hm ht
  rw [show ridgeMaximum m 2 t=F m t from exact_multiple_three q hq ht] at hh
  have norms := (optimal_invariants hm ht U hU hh).1
  let e := (@finSumFinEquiv m d).symm
  let V : RMat (m+d) 2 := fun i a => (e i).elim (fun k => U k a) (fun _ => 0)
  have left (i : Fin m) (a : Fin 2) : V (e.symm (Sum.inl i)) a=U i a := by simp [V]
  have right (i : Fin d) (a : Fin 2) : V (e.symm (Sum.inr i)) a=0 := by simp [V]
  have hV : Parseval V := by
    ext a b
    change (∑ i, V i a*V i b)=_
    rw [← e.symm.sum_comp (fun i => V i a*V i b),Fintype.sum_sum_type]
    simp only [left,right,zero_mul,sum_const_zero,add_zero]
    exact congrArg (fun A : Square 2 => A a b) hU
  apply lower_of_frame (by dsimp [m]; omega) ht V hV
  intro i j hij
  obtain ⟨i,rfl⟩ := e.symm.surjective i
  obtain ⟨j,rfl⟩ := e.symm.surjective j
  obtain ⟨h1,h0⟩ := padding_inequalities (show 0<m by omega) ht
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simpa only [rowCost,VolumePlanar.lev,VolumePlanar.minor,left] using
        hh i j (by intro h; subst j; exact hij rfl)
    | inr j =>
      simpa only [rowCost,VolumePlanar.lev,VolumePlanar.minor,left,right,zero_pow
        (by decide : 2≠0),add_zero,mul_zero,sub_zero,← norms i] using h1
  | inr i =>
    cases j with
    | inl j =>
      simpa only [rowCost,VolumePlanar.lev,VolumePlanar.minor,left,right,zero_pow
        (by decide : 2≠0),zero_add,add_zero,zero_mul,sub_zero,← norms j] using h1
    | inr j =>
      simpa [rowCost,VolumePlanar.lev,VolumePlanar.minor,right] using h0

theorem omission_bounds {n : ℕ} (hn : 4 ≤ n) (e : Fin 2 ↪ Fin n) {t : ℝ} (ht : 0<t) :
    F (3*(n/3)) t ≤ x (matchedSpectrum e t) (n-2) ∧ x (matchedSpectrum e t) (n-2) ≤ F n t := by
  rw [matched_numerator e (by omega) ht]
  constructor
  · have h := padded_lower (n/3) (n%3) (by omega) ht
    rwa [show 3*(n/3)+n%3=n by omega] at h
  · exact maximum_upper (by omega) ht

end
end VolumePaper.PairSharp
