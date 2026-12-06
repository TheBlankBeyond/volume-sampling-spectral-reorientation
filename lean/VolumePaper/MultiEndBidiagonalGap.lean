import VolumePaper.MultiEndGaussianOperator

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Young's inequality absorbs each off-diagonal interaction into its
two endpoints. Nonuniform edge and diagonal bounds are retained. -/
theorem bidiagonal_form_floor {r : ℕ} (d c : Fin (r+1)→ℝ) (u : Fin r→ℝ) {s : ℝ}
    (cn : ∀i,0≤c i) (un : ∀i,0≤u i) (diag : ∀i,s+c i≤d i)
    (left : ∀i,u i≤c i.castSucc) (right : ∀i,u i≤c i.succ) (x : Fin (r+1)→ℝ) :
    s*(∑i,x i^2) ≤ (∑i,d i*x i^2)+∑i,u i*x i.castSucc*x i.succ := by
  let w (i : Fin (r+1)) := c i*x i^2
  have non (i) : 0≤w i := mul_nonneg (cn i) (sq_nonneg _)
  have edge (i : Fin r) : -(w i.castSucc+w i.succ)≤2*(u i*x i.castSucc*x i.succ) := by
    dsimp only [w]
    have t := mul_nonneg (un i) (sq_nonneg (x i.castSucc+x i.succ))
    nlinarith only [t,mul_le_mul_of_nonneg_right (left i) (sq_nonneg (x i.castSucc)),
      mul_le_mul_of_nonneg_right (right i) (sq_nonneg (x i.succ))]
  have cost := sum_le_sum (s:=univ) (fun i _ => edge i)
  rw [sum_neg_distrib,sum_add_distrib,←mul_sum] at cost
  have last := Fin.sum_univ_castSucc w
  have first := Fin.sum_univ_succ w
  have mid := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_right (diag i) (sq_nonneg (x i)))
  simp only [add_mul,sum_add_distrib,←mul_sum] at mid
  change s*(∑i,x i^2)+(∑i,w i)≤_ at mid
  linarith only [cost,last,first,mid,non (Fin.last r),non 0]

/-- The usual chi bidiagonal profile has spectral gap at least sqrt(t)
before its two additive radius errors. -/
theorem bidiagonal_radius_gap {t : ℕ} {i : ℕ} (it : i≤t) :
    Real.sqrt (t:ℝ)+Real.sqrt ((t-i:ℕ):ℝ)≤Real.sqrt ((4*t-i:ℕ):ℝ) := by
  have sub : t-i≤t := Nat.sub_le _ _
  have rt := Real.sqrt_le_sqrt (show ((t-i:ℕ):ℝ)≤t by exact_mod_cast sub)
  have nn := Real.sqrt_nonneg (t:ℝ)
  have prod := mul_le_mul_of_nonneg_left rt nn
  apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr
  have a := Real.sq_sqrt (Nat.cast_nonneg t)
  have b := Real.sq_sqrt (Nat.cast_nonneg (t-i))
  rw [Nat.cast_sub (by omega : i≤4*t),Nat.cast_mul,Nat.cast_ofNat]
  have bi : ((t-i:ℕ):ℝ)=(t:ℝ)-i := Nat.cast_sub it
  nlinarith only [prod,a,b,bi]

/-- A bidiagonal matrix with Gaussian radius offsets c therefore obeys
a dimension-explicit lower energy bound, valid on all physical directions. -/
theorem gaussian_bidiagonal_form {r : ℕ} {c : ℝ} (cn : 0≤c)
    (d : Fin (r+1)→ℝ) (u : Fin r→ℝ) (un : ∀i,0≤u i)
    (diag : ∀i,Real.sqrt ((4*(r+1)-i.val:ℕ):ℝ)-c≤d i)
    (up : ∀i,u i≤Real.sqrt ((r-i.val:ℕ):ℝ)+c)
    (x : Fin (r+1)→ℝ) :
    (Real.sqrt ((r+1:ℕ):ℝ)-2*c)*(∑i,x i^2)≤
      (∑i,d i*x i^2)+∑i,u i*x i.castSucc*x i.succ := by
  let w (i : Fin (r+1)) := Real.sqrt ((r+1-i.val:ℕ):ℝ)+c
  apply bidiagonal_form_floor d w u (fun i => by dsimp only [w]; positivity) un _ _ _ x
  · intro i
    have gap := bidiagonal_radius_gap (t:=r+1) (i:=i.val) i.isLt.le
    dsimp only [w]
    linarith only [gap,diag i]
  · intro i
    apply (up i).trans
    dsimp only [w]
    exact add_le_add (Real.sqrt_le_sqrt (by exact_mod_cast (show r-i.val≤r+1-i.castSucc.val by simp; omega))) le_rfl
  · intro i
    simpa [w] using up i

#print axioms gaussian_bidiagonal_form
end VolumePaper.MultiEnd

