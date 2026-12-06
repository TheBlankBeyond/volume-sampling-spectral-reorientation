import VolumePaper.MultiEndCoefficient

namespace VolumePaper.MultiEnd
open Real

/-- Combine the bridge and conditional-noise estimates in original
physical units, with a separate explicit debit for each finite error. -/
theorem direct_two_score_assembly {N b q q₀ H d T B W E τ L l x : ℝ}
    (np : 0<N) (bp : 0<b) (q0 : 0<q₀) (room : q₀≤q) (hn : 0≤H)
    (dn : 0≤d) (ds : d≤1) (tn : 0≤τ) (bn : 0≤B)
    (noise : T-B-E≤N/q*W)
    (cost : N*(d*((B-τ)/b)*(H-1))+N*(d*((W-τ)/q)*H)-l*L≤x) :
    d*H*(T+(N/b-1)*B-E-τ*(N/b+N/q₀))-(N/b)*B-l*L≤x := by
  have qp := q0.trans_le room
  have rate : N/q≤N/q₀ := div_le_div_of_nonneg_left np.le q0 room
  have eta := mul_le_mul_of_nonneg_left rate tn
  have pay : d*(N/b)*(B-τ)≤(N/b)*B := by
    have a := mul_le_mul_of_nonneg_left (sub_le_self B tn) (mul_nonneg dn (div_nonneg np.le bp.le))
    have b' := mul_le_mul_of_nonneg_right ds (mul_nonneg (div_nonneg np.le bp.le) bn)
    linarith only [a,b']
  have combine : T+(N/b-1)*B-E-τ*(N/b+N/q₀)≤(N/b)*(B-τ)+(N/q)*(W-τ) := by
    linarith only [noise,eta]
  have all := mul_le_mul_of_nonneg_left combine (mul_nonneg dn hn)
  apply le_trans _ cost
  convert (sub_le_sub_right (sub_le_sub all pay) (l*L)) using 1 <;> ring

/-- The bridge excess yields r/m of the entire clipped tail at finite
aspect, since b=N−r of its largest axes go into the bridge. -/
theorem direct_bridge_premium {N r b m B T : ℝ} (bp : 0<b) (mp : 0<m) (rn : 0≤r)
    (size : r+b=N) (mass : (b/m)*T≤B) : (r/m)*T≤(N/b-1)*B := by
  have cmp := mul_le_mul_of_nonneg_left mass (div_nonneg rn bp.le)
  calc (r/m)*T=(r/b)*((b/m)*T) := by field_simp
       _ ≤ _ := cmp
       _ = _ := by rw [←size]; field_simp; ring

#print axioms direct_two_score_assembly
#print axioms direct_bridge_premium
end VolumePaper.MultiEnd
