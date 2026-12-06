import VolumePaper.MultiEndGaussianRadialDensity
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma

namespace VolumePaper.MultiEnd
open Module Finset Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators

/-- All positive and negative radial moments of the genuine d-coordinate
standard Gaussian, throughout their full open integrability range. -/
theorem gaussian_radius_rpow_moment {d : ℕ} (dp : 0<d) {v : ℝ} (fit : -(d:ℝ)<v) :
    (∫x,(basisRadius x)^v ∂(standardCoordinates d))=
      (2:ℝ)^(v/2)*Gamma (((d:ℝ)+v)/2)/Gamma ((d:ℝ)/2) := by
  let E := EuclideanSpace ℝ (Fin d)
  letI : Nonempty (Fin d) := ⟨⟨0,dp⟩⟩
  let C := (sqrt (2*π))⁻¹^d*((d:ℝ)*(volume : Measure E).real (Metric.ball 0 1))/2
  have dr : 0<(d:ℝ) := by exact_mod_cast dp
  have shape (q : ℝ) (hq : -(d:ℝ)<q) :
      (∫x,(basisRadius x)^q ∂(standardCoordinates d))=
        C*(2:ℝ)^(((d:ℝ)+q)/2)*Gamma (((d:ℝ)+q)/2) := by
    rw [gaussian_radius_integral d (fun y=>y^q)]
    have polar := integral_fun_norm_addHaar (volume : Measure E) (fun y : ℝ=>exp (-(y^2)/2)*y^q)
    have dim : finrank ℝ E=d := by simp [E]
    rw [dim,nsmul_eq_mul,smul_eq_mul] at polar
    rw [polar]
    let b := (d:ℝ)-1+q
    have support : (fun y : ℝ=>y^(d-1) • (exp (-(y^2)/2)*y^q)) =ᵐ[volume.restrict (Ioi (0:ℝ))]
        fun y=>y^b*exp (-(1/2:ℝ)*y^(2:ℝ)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y yp
      change 0<y at yp
      have k : ((d-1:ℕ):ℝ)=(d:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤d),Nat.cast_one]
      dsimp only [b]
      rw [Real.rpow_add yp,←k,Real.rpow_natCast,Real.rpow_two,smul_eq_mul]
      rw [show -(y^2)/2=-(1/2:ℝ)*y^2 by ring]
      ring
    rw [integral_congr_ae support,integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ)<2)
      (by dsimp [b]; linarith : -1<b) (by norm_num : 0<(1/2:ℝ))]
    rw [show b+1=(d:ℝ)+q by dsimp [b]; ring]
    have power : (1/2:ℝ)^(-((d:ℝ)+q)/2)=(2:ℝ)^(((d:ℝ)+q)/2) := by
      rw [one_div,Real.inv_rpow (by norm_num),←Real.rpow_neg (by norm_num)]
      congr 1; ring
    rw [power]
    dsimp only [C]
    ring
  have normal := shape 0 (by linarith)
  simp only [Real.rpow_zero,integral_const,probReal_univ,one_smul,add_zero] at normal
  have gd := Real.Gamma_pos_of_pos (show 0<(d:ℝ)/2 by positivity)
  have pe : (2:ℝ)^(((d:ℝ)+v)/2)=(2:ℝ)^((d:ℝ)/2)*(2:ℝ)^(v/2) := by
    rw [←Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [shape v fit,pe]
  apply (eq_div_iff gd.ne').mpr
  calc
    _ = (C*2^((d:ℝ)/2)*Gamma ((d:ℝ)/2))*(2^(v/2)*Gamma (((d:ℝ)+v)/2)) := by ring
    _ = _ := by rw [←normal,one_mul]
#print axioms gaussian_radius_rpow_moment
end VolumePaper.MultiEnd

