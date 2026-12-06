import VolumePaper.MultiEndOmissionPowers

namespace VolumePaper.MultiEnd
open Real Filter
open scoped Topology

/-- Remove the bounded tail truncation and rectangular remainder from
the physical per-dimension inequality at fixed tolerances. -/
theorem omission_fixed_loss_transfer {k m r : ℕ→ℕ} {S T a D D₀ Z : ℕ→ℝ}
    {h δ ε p z : ℝ} (hp : 0<h) (ds : δ<1) (ep : 0<ε)
    (rank : Tendsto (fun n=>(r n:ℝ)/m n) atTop (𝓝 1))
    (pref : Tendsto (fun n=>a n/((k n:ℝ)+1)) atTop (𝓝 p))
    (cost : Tendsto (fun n=>D₀ n/D n) atTop (𝓝 0))
    (nulls : Tendsto (fun n=>sqrt (m n:ℝ)*((r n:ℝ)-m n)/D n) atTop (𝓝 0))
    (finite : ∀ᶠn in atTop,m n≤r n ∧ 0<a n ∧ 0<D n ∧ 0≤D₀ n ∧ 1≤S n ∧ S n-ε≤T n)
    (floor : ∀ᶠn in atTop,
      (a n/((k n:ℝ)+1))/(1+D₀ n/D n)*
        (((1-δ)*(T n/S n)*h)*(sqrt (m n:ℝ)/sqrt (r n))-sqrt (m n:ℝ)*((r n:ℝ)-m n)/(D n*S n))≤Z n)
    (below : z<p*((1-δ)*(1-ε)*h)) : ∀ᶠn in atTop,z≤Z n := by
  let P (n : ℕ) := (a n/((k n:ℝ)+1))/(1+D₀ n/D n)
  let R (n : ℕ) := sqrt (m n:ℝ)/sqrt (r n)
  let E (n : ℕ) := sqrt (m n:ℝ)*((r n:ℝ)-m n)/D n
  let c := (1-δ)*(1-ε)*h
  have den : Tendsto (fun n=>1+D₀ n/D n) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).add cost
  have pl : Tendsto P atTop (𝓝 p) := by simpa [P] using pref.div den one_ne_zero
  have rl : Tendsto R atTop (𝓝 1) := by
    have rev : Tendsto (fun n=>(m n:ℝ)/r n) atTop (𝓝 1) := by
      simpa only [inv_div,inv_one] using rank.inv₀ one_ne_zero
    simpa only [R,sqrt_div (Nat.cast_nonneg _),sqrt_one] using rev.sqrt
  have lim : Tendsto (fun n=>P n*(c*R n-E n)) atTop (𝓝 (p*c)) := by
    simpa only [mul_one,sub_zero] using pl.mul ((rl.const_mul c).sub nulls)
  filter_upwards [lim.eventually_const_lt below,floor,finite] with n cut low b
  obtain ⟨ord,ap,dp,dn,smin,retained⟩ := b
  have sp := zero_lt_one.trans_le smin
  have sig : 1-ε≤T n/S n := (le_div_iff₀ sp).mpr (by
    have hh := mul_le_mul_of_nonneg_left smin ep.le
    linarith only [retained,hh])
  have coef : c≤(1-δ)*(T n/S n)*h :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sig (sub_pos.mpr ds).le) hp.le
  have en : 0≤E n := div_nonneg (mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr ord))) dp.le
  have debit : sqrt (m n:ℝ)*((r n:ℝ)-m n)/(D n*S n)≤E n := by
    rw [←div_div]
    exact (div_le_self en smin)
  have rn : 0≤R n := div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have pn : 0≤P n := by dsimp [P]; positivity
  exact cut.le.trans ((mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_right coef rn) debit) pn).trans low)

#print axioms omission_fixed_loss_transfer
end VolumePaper.MultiEnd
