import VolumePaper.MultiEndWishartRadialFactors
import VolumePaper.MultiEndWishartDecomposition
import VolumePaper.MultiEndWishartRectangularTrace

namespace VolumePaper.MultiEnd
open Finset Real Matrix VolumePaper.Model
open scoped BigOperators NNReal

def chiDF (s r : ℕ) (i : ℕ) := s+r-i
def offDF (r : ℕ) (i : ℕ) := r-(i+1)
noncomputable def chiNominal (s r : ℕ) (i : ℕ) : ℝ := sqrt (chiDF s r i)
noncomputable def offNominal (r : ℕ) (i : ℕ) : ℝ := sqrt (offDF r i)

theorem chi_trial_power_identity {s r : ℕ} {d u : Fin r→ℝ} (dp : ∀i,0<d i)
    (up : ∀i,i.val+1<r→0<u i) (w : Fin r→Fin r→ℝ) (t : ℝ) :
    (∏i : Fin r, ((radialPower (chiDF s r i.val) (t*chiDiagonalFlux w i) (d i) : ℝ)*
      (radialPower (offDF r i.val) (-(t*chiSuperFlux w i)) (u i) : ℝ)))=
      exp (t*(wishartTraceTangent w (chiNominal s r) (offNominal r)-
        wishartTraceTangent w (zeroExtend d) (zeroExtend u))) := by
  rw [wishart_tangent_decomposition,mul_sum,exp_sum]
  apply prod_congr rfl
  intro i _
  have df : 0<chiDF s r i.val := by dsimp only [chiDF]; omega
  rw [radial_power_exponential df (dp i)]
  have extD : zeroExtend d i.val=d i := by simp [zeroExtend,i.isLt]
  have extU : zeroExtend u i.val=u i := by simp [zeroExtend,i.isLt]
  rw [extD,extU]
  by_cases gap : i.val+1<r
  · have uf : 0<offDF r i.val := by dsimp only [offDF]; omega
    rw [radial_power_exponential uf (up i gap),←exp_add]
    congr 1
    dsimp [chiNominal,offNominal]
    ring
  · rw [last_super_flux_zero w i (by omega)]
    simp only [mul_zero,neg_zero,radialPower,Real.rpow_zero,zero_mul,sub_zero]
    change _*(1:ℝ)=_
    rw [mul_one]
    congr 1
    dsimp only [chiNominal]
    ring

theorem chi_trial_small_trace {s r : ℕ} {d u : Fin r→ℝ} (dp : ∀i,0<d i)
    (up : ∀i,i.val+1<r→0<u i) (w : Fin r→Fin r→ℝ) (wn : ∀i j,0≤w i j) {t h : ℝ} (tn : 0≤t)
    (small : ((rectangularChiStair s r d u)ᵀ*rectangularChiStair s r d u)⁻¹.trace≤h) :
    1 ≤ exp (t*(h-wishartTraceTangent w (chiNominal s r) (offNominal r)))*
      ∏i : Fin r,((radialPower (chiDF s r i.val) (t*chiDiagonalFlux w i) (d i) : ℝ)*
        (radialPower (offDF r i.val) (-(t*chiSuperFlux w i)) (u i) : ℝ)) := by
  rw [chi_trial_power_identity dp up,←exp_add]
  apply Real.one_le_exp
  have floor : wishartTraceTangent w (zeroExtend d) (zeroExtend u)≤h :=
    (rectangular_chi_trace_support dp up w wn).trans small
  linarith only [mul_le_mul_of_nonneg_left floor tn]

#print axioms chi_trial_small_trace
end VolumePaper.MultiEnd

