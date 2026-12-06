import VolumePaper.FixedEndInverseWalshWeights

namespace VolumePaper.FixedEnd
open scoped Classical
noncomputable section

/-- The explicit manuscript ceiling accommodates the deterministic binary
field construction at every real tolerance between zero and one. -/
theorem field_discrepancy_parameters (f : ℝ) (hf : 0<f) (h1 : f<1) :
    ∃ b : ℕ,(Real.sqrt ((2:ℝ)^b))⁻¹≤f ∧
      ((2:ℝ)^b)^2+2^b+1+(Real.sqrt ((2:ℝ)^b))⁻¹≤
        (⌈(30/f)^4⌉₊:ℝ) := by
  obtain ⟨k,lo,hi⟩ := exists_nat_pow_near (show 1≤f⁻¹ from (one_le_inv₀ hf).mpr h1.le)
    (show (1:ℝ)<2 by norm_num)
  let u := (2:ℝ)^(k+1)
  have up : 0<u := by dsimp [u]; positivity
  have ul : 1≤u := show 1≤(2:ℝ)^(k+1) from one_le_pow₀ (by norm_num)
  have inv : u⁻¹≤f := (inv_le_comm₀ up hf).mpr hi.le
  have lim : u≤2/f := by
    dsimp [u]
    rw [pow_succ,div_eq_mul_inv,mul_comm (2:ℝ)]
    linarith
  refine ⟨(k+1)+(k+1),?_,?_⟩
  all_goals rw [pow_add,Real.sqrt_mul_self up.le]
  · exact inv
  · change (u*u)^2+u*u+1+u⁻¹≤_
    have q : 1≤u*u := by simpa using mul_le_mul ul ul zero_le_one up.le
    have u2 : u*u≤(u*u)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr q) (mul_nonneg up.le up.le)]
    have u4 : 1≤(u*u)^2 := by
      simpa [pow_two] using mul_le_mul q q zero_le_one (mul_nonneg up.le up.le)
    have iu : u⁻¹≤1 := (inv_le_one₀ up).mpr ul
    apply le_trans _ (Nat.le_ceil _)
    calc
      (u*u)^2+u*u+1+u⁻¹ ≤ (2*u)^4 := by nlinarith only [u2,u4,iu]
      _ ≤ (30/f)^4 := by
        apply pow_le_pow_left₀ (by positivity)
        nlinarith only [lim,show 0≤f⁻¹ by positivity,show 2/f=2*f⁻¹ by ring,show 30/f=30*f⁻¹ by ring]

end
end VolumePaper.FixedEnd

