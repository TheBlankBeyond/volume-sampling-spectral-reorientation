import VolumePaper.MultiEndGaussianRadiusMoments
import VolumePaper.MultiEndWishartChiProduct

namespace VolumePaper.MultiEnd
open Real Finset MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def normalizedChiSq {d : ℕ} (x : Fin d→ℝ) : ℝ := (basisRadius x)^2/d

theorem gaussian_normalized_chi_moment {d : ℕ} (dp : 0<d) {t : ℝ} (fit : -(d:ℝ)/2<t) :
    (∫x,(normalizedChiSq x)^t ∂standardCoordinates d)=
      (2/(d:ℝ))^t*Gamma ((d:ℝ)/2+t)/Gamma ((d:ℝ)/2) := by
  have dr : 0<(d:ℝ) := by exact_mod_cast dp
  have eq (x : Fin d→ℝ) : normalizedChiSq x ^ t=(basisRadius x)^(2*t)/(d:ℝ)^t := by
    have rad : 0≤basisRadius x := Real.sqrt_nonneg _
    rw [normalizedChiSq,Real.div_rpow (sq_nonneg _) dr.le,←Real.rpow_two,←Real.rpow_mul rad]
  simp_rw [eq]
  rw [integral_div,gaussian_radius_rpow_moment dp (by linarith : -(d:ℝ)<2*t),
    show (2*t)/2=t by ring,show ((d:ℝ)+2*t)/2=(d:ℝ)/2+t by ring,Real.div_rpow (by norm_num) dr.le]
  ring

theorem integrable_normalized_chi_moment {d : ℕ} (dp : 0<d) {t : ℝ} (fit : -(d:ℝ)/2<t) :
    Integrable (fun x => (normalizedChiSq x)^t) (standardCoordinates d) := by
  have dr : 0<(d:ℝ) := by exact_mod_cast dp
  have g1 := Real.Gamma_pos_of_pos (show 0<(d:ℝ)/2+t by linarith)
  have g0 := Real.Gamma_pos_of_pos (show 0<(d:ℝ)/2 by positivity)
  by_contra h
  have v := gaussian_normalized_chi_moment dp fit
  rw [integral_undef h] at v
  exact (ne_of_lt (by positivity : 0<(2/(d:ℝ))^t*Gamma ((d:ℝ)/2+t)/Gamma ((d:ℝ)/2))) v

theorem chi_positive_log_moment {d : ℕ} (dp : 0<d) (p : ℕ) :
    (∫x,(normalizedChiSq x)^p ∂standardCoordinates d)≤exp ((p:ℝ)*(p-1)/d) := by
  have dr : 0<(d:ℝ) := by exact_mod_cast dp
  have g0 := Real.Gamma_pos_of_pos (show 0<(d:ℝ)/2 by positivity)
  simp_rw [←Real.rpow_natCast]
  rw [gaussian_normalized_chi_moment dp (by linarith only [dr,Nat.cast_nonneg (α:=ℝ) p] : -(d:ℝ)/2<(p:ℝ)),
    Real.rpow_natCast,gamma_integer_product (by positivity)]
  calc
    _ = (∏j∈range p, (2/(d:ℝ))*((d:ℝ)/2+j)) := by
      rw [prod_mul_distrib,prod_const,card_range]
      field_simp
    _ = (∏j∈range p, (1+(2*j:ℝ)/d)) := by
      apply prod_congr rfl
      intro j _
      field_simp
    _ ≤ _ := half_chi_positive_product dr p

theorem chi_negative_log_moment {d : ℕ} {p : ℕ} (room : 2*(p:ℝ)<d) :
    (∫x,(normalizedChiSq x)^(-(p:ℝ)) ∂standardCoordinates d)≤exp ((p:ℝ)*(p+1)/(d-2*p)) := by
  have dr : 0<(d:ℝ) := by linarith only [room,Nat.cast_nonneg (α:=ℝ) p]
  have dp : 0<d := by exact_mod_cast dr
  have g0 := Real.Gamma_pos_of_pos (show 0<(d:ℝ)/2 by positivity)
  have g1 := Real.Gamma_pos_of_pos (show 0<(d:ℝ)/2-(p:ℝ) by linarith)
  have gp := gamma_integer_inverse (x:=(d:ℝ)/2) p (by linarith)
  have ratio : Gamma ((d:ℝ)/2-(p:ℝ))/Gamma ((d:ℝ)/2)=(∏j∈range p,((d:ℝ)/2-(j+1)))⁻¹ := by
    rw [←gp,div_eq_mul_inv,mul_inv_rev,mul_left_comm,mul_inv_cancel₀ g1.ne',mul_one]
  rw [gaussian_normalized_chi_moment dp (by linarith : -(d:ℝ)/2< -(p:ℝ)),←sub_eq_add_neg,Real.rpow_neg (by positivity),Real.rpow_natCast]
  calc
    _ = ((∏j∈range p, (2/(d:ℝ))*((d:ℝ)/2-(j+1))))⁻¹ := by
      rw [mul_div_assoc,ratio,prod_mul_distrib,prod_const,card_range,mul_inv_rev]
      ring
    _ = (∏j∈range p, (1-(2*(j+1):ℝ)/d)⁻¹) := by
      rw [←prod_inv_distrib]
      apply prod_congr rfl
      intro j _
      congr 1
      field_simp
    _ ≤ _ := half_chi_negative_product p room

#print axioms chi_positive_log_moment
#print axioms chi_negative_log_moment
end VolumePaper.MultiEnd


