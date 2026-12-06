import VolumePaper.MultiEndDirectScoreAssembly

namespace VolumePaper.MultiEnd
open Real

theorem direct_deal_error {N q q₀ e k C S B T d c η h W : ℝ}
    (np : 0≤N) (qpos : 0<q₀) (cut : q₀≤q) (ep : 0≤e) (ec : e≤k-q₀) (cp : 0≤c)
    (mass : B+C+S=T) (seen : q*(C+S-d*c-η)-N*(e*h)*(h*c)≤N*W) :
    T-B-(d*c+η+N/q₀*(k-q₀)*h^2*c)≤N/q*W := by
  have qp := qpos.trans_le cut
  have rate : N/q≤N/q₀ := div_le_div_of_nonneg_left np qpos cut
  have spent : N/q*e*h^2*c≤N/q₀*(k-q₀)*h^2*c :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul rate ec ep (div_nonneg np qpos.le)) (sq_nonneg _)) cp
  have raw : C+S-d*c-η-N/q*e*h^2*c≤N/q*W := by
    rw [show N/q*W=(N*W)/q by ring,show N/q*e*h^2*c=(N*e*h^2*c)/q by ring]
    apply (le_div_iff₀ qp).mpr
    rw [sub_mul,div_mul_cancel₀ _ qp.ne']
    linarith only [seen]
  linarith only [mass,raw,spent]

end VolumePaper.MultiEnd

