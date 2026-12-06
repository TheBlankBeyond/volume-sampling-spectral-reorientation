import VolumePaper.MultiEndHaarPairingRate
import Mathlib.Data.Nat.Choose.Bounds

namespace VolumePaper.MultiEnd
open Real Filter
open scoped Topology ENNReal

/-- The elementary trace-pairing estimate beats every fixed exponential
pattern entropy when the physical capped weights have linear effective rank.
L is fixed before the dimension limit. -/
theorem pairing_entropy_eventually {r N : ℕ→ℕ} (grow : Tendsto r atTop atTop)
    {K β δ : ℝ} (bp : 0<β) (dp : 0<δ) (counts : ∀ᶠn in atTop,(N n:ℝ)≤K*r n)
    {T M : ℕ→ℝ} (pos : ∀ᶠn in atTop,0<M n) (mass : ∀ᶠn in atTop,β*(r n:ℝ)≤T n/M n) :
    ∃L : ℕ,0<L ∧ ∀ᶠn in atTop,L≤r n ∧
      (2:ℝ≥0∞)^(N n)*(((r n).choose L:ℝ≥0∞)*
        ENNReal.ofReal (exp (-(δ^2/(128*M n))*((L:ℝ)*T n)))) < ENNReal.ofReal (δ/4) := by
  let d := δ^2*β/128
  have dpos : 0<d := by dsimp [d]; positivity
  obtain ⟨L,large⟩ := exists_nat_gt (max 0 ((K*log 2+1)/d))
  have lp : 0<L := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) large)
  have rate : K*log 2+1 < (L:ℝ)*d := (div_lt_iff₀ dpos).mp ((le_max_right _ _).trans_lt large)
  refine ⟨L,lp,?_⟩
  have rg := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow
  have lim := (tendsto_pow_mul_exp_neg_atTop_nhds_zero L).comp rg
  filter_upwards [grow.eventually_ge_atTop L,counts,pos,mass,lim.eventually_lt_const (show 0<δ/4 by positivity)]
    with n size card mp wm almost
  refine ⟨size,?_⟩
  have mval := mul_le_mul_of_nonneg_left wm (show 0≤δ^2*(L:ℝ)/128 by positivity)
  have rbound := mul_le_mul_of_nonneg_right rate.le (Nat.cast_nonneg (r n) : 0≤(r n:ℝ))
  have cb := mul_le_mul_of_nonneg_right card (show 0≤log 2 by positivity)
  have expo : (N n:ℝ)*log 2 -δ^2/(128*M n)*((L:ℝ)*T n) ≤ -(r n:ℝ) := by
    dsimp only [d] at rbound
    convert (show (N n:ℝ)*log 2 - (δ^2*(L:ℝ)/128)*(T n/M n)≤ -(r n:ℝ) by
      linarith only [cb,mval,rbound]) using 1 <;> ring
  have factor : (2:ℝ)^(N n)=exp ((N n:ℝ)*log 2) := by rw [exp_nat_mul,exp_log (by norm_num)]
  have choose : ((r n).choose L:ℝ)≤(r n:ℝ)^L := by exact_mod_cast Nat.choose_le_pow (r n) L
  have bound : (2:ℝ)^(N n)*(((r n).choose L:ℝ)*exp (-(δ^2/(128*M n))*((L:ℝ)*T n)))<δ/4 := by
    rw [factor,mul_left_comm,←exp_add]
    have expb := exp_le_exp.mpr expo
    exact (mul_le_mul choose (by simpa only [sub_eq_add_neg,neg_mul] using expb)
      (exp_pos _).le (pow_nonneg (Nat.cast_nonneg _) _)).trans_lt almost
  have eq := (ENNReal.ofReal_lt_ofReal_iff (show 0<δ/4 by positivity)).mpr bound
  simpa only [ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)^(N n)),
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_pow (by norm_num : 0≤(2:ℝ)),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast] using eq

#print axioms pairing_entropy_eventually
end VolumePaper.MultiEnd
