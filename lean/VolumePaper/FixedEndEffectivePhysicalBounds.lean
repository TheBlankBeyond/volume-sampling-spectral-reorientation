import VolumePaper.FixedEndEffectivePhysical
import VolumePaper.FixedEndEffectiveCoefficients
import VolumePaper.FixedEndEffectiveCuts

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators Classical
noncomputable section

private theorem positive_flat_coeff_floor {r b : ℕ} (hb : 0<b) (a : Fin r → ℝ) (ha : ∀ j,0<a j)
    (h : ℝ) (j : ℕ) (size : flatCoefficientError a j≤h*(b:ℝ)*trialCoefficientAt a 1 j) :
    (1-h)*trialCoefficientAt a 1 j≤elementary (inverseFlatSpectrum a b 1) j := by
  have err := (effective_flat_coefficient hb a ha j).2
  have bp : 0<(b:ℝ) := by exact_mod_cast hb
  have e : flatCoefficientError a j/(b:ℝ)≤h*trialCoefficientAt a 1 j :=
    (div_le_iff₀ bp).mpr (size.trans_eq (by ring))
  linarith only [e,err]

/-- A finite, algebraic upper certificate for the positive direct physical
constant. All demands on b become weaker as b increases. -/
theorem effective_direct_physical_bound {r b k : ℕ} (hb : 0<b) (hk : k<r+b)
    (a : Fin r → ℝ) (ha : ∀ j,0<a j) (h T : ℝ) (hp : 0≤h) (h1 : h<1)
    (dims : (r:ℝ)≤h*(b:ℝ))
    (coeff : flatCoefficientError a (k+1)≤h*(b:ℝ)*trialCoefficientAt a 1 (k+1))
    (game : finiteVirtualValue (r+b) (directRidge (k:=k) (diagonal a)⁻¹)≤T) :
    C (r+b) k≤(1+(1+h)*T)*trialCoefficientAt a 1 k /
      (((k:ℝ)+1)*((1-h)*trialCoefficientAt a 1 (k+1))) := by
  let w := inverseFlatSpectrum a b 1
  let D := (diagonal a)⁻¹
  let F := finiteVirtualValue (r+b) (directRidge (k:=k) D)
  have wp := inverse_flat_positive a ha 1 one_pos hb
  have e0 := (effective_flat_coefficient hb a ha k).1
  have el := positive_flat_coeff_floor hb a ha h (k+1) coeff
  have bp : 0<(b:ℝ) := by exact_mod_cast hb
  have c : ((r+b:ℕ):ℝ)/(b:ℝ)≤1+h := (div_le_iff₀ bp).mpr (by push_cast; linarith only [dims])
  have pF : 0≤F := by
    obtain ⟨V,cv⟩ := normalized_frame_exists (Nat.le_add_right r b)
    obtain ⟨f,vf⟩ := finite_value_word hk.le (directRidge D) D⁻¹.trace
      (fun X => (direct_ridge_bounds D (posDef_diagonal_iff.mpr ha).inv X).2) V cv
    exact (direct_ridge_bounds D (posDef_diagonal_iff.mpr ha).inv _).1.trans vf
  have xcap := (effective_direct_flat_value hb hk.le a ha).trans (add_le_add_right
    (mul_le_mul c game pF (by linarith)) 1)
  have x0 := universal_x_nonnegative hk.le w wp
  have d0 := trial_coefficient_positive a ha 1 one_pos k
  have d1 := trial_coefficient_positive a ha 1 one_pos (k+1)
  have en : 0<elementary w k := universal_elementary_positive hk.le w wp
  have es : 0<elementary w (k+1) := universal_elementary_positive hk w wp
  apply (universal_C_le_rho hk w wp).trans
  rw [rho,y,div_div_eq_mul_div]
  apply div_le_div₀
  · exact mul_nonneg (x0.trans xcap) d0.le
  · exact mul_le_mul xcap (sub_nonneg.mp e0) en.le (x0.trans xcap)
  · exact mul_pos (by positivity) (mul_pos (sub_pos.mpr h1) d1)
  · exact mul_le_mul_of_nonneg_left el (by positivity)

/-- A finite upper certificate for the inverse physical constant, with
unit-dust spectrum and all finite coefficients in the original dimensions. -/
theorem effective_inverse_physical_bound {r b k : ℕ} (hb : 0<b) (hk : 0<k) (kn : k≤r+b)
    (a : Fin r → ℝ) (ha : ∀ j,0<a j) (h T : ℝ) (hp : 0<h) (h1 : h<1)
    (dims : (r:ℝ)≤h*(b:ℝ)) (small : ∀ j,1≤h*(b:ℝ)*a j)
    (omitted : (k:ℝ)-1≤h*((r+b:ℕ):ℝ))
    (coeff : flatCoefficientError a (k-1)≤h*(b:ℝ)*trialCoefficientAt a 1 (k-1))
    (game : finiteVirtualValue (r+b) (inverseRidge (k:=k) 1 (diagonal (fun j => Real.sqrt (a j))))≤T) :
    C (r+b) (r+b-k)≤T*trialCoefficientAt a 1 k/((1-h)^3*trialCoefficientAt a 1 (k-1)) := by
  let n := r+b
  let w := inverseFlatSpectrum a b 1
  let v := fun i => (w i)⁻¹
  have wp := inverse_flat_positive a ha 1 one_pos hb
  have vp : ∀ j,0<v j := fun j => inv_pos.mpr (wp j)
  have bpos : 0<(b:ℝ) := by exact_mod_cast hb
  have npos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by dsimp [n]; omega)
  have ht := sub_pos.mpr h1
  have small' j : 1/(b:ℝ)≤h*a j := (div_le_iff₀ bpos).mpr ((small j).trans_eq (by ring))
  have ratio : (n:ℝ)*(1/(b:ℝ))≤1+h := by
    rw [one_div,←div_eq_mul_inv]
    apply (div_le_iff₀ bpos).mpr
    dsimp only [n]
    push_cast
    linarith only [dims]
  have p := (effective_inverse_flat_value hb kn a ha h hp.le h1 small' ratio).trans
    (div_le_div_of_nonneg_right game ht.le)
  have dn : 0<trialCoefficientAt a 1 k := trial_coefficient_positive a ha 1 one_pos _
  have dd : 0<trialCoefficientAt a 1 (k-1) := trial_coefficient_positive a ha 1 one_pos _
  have el := positive_flat_coeff_floor hb a ha h (k-1) coeff
  have eu := sub_nonneg.mp (effective_flat_coefficient hb a ha k).1
  have eP := universal_elementary_positive kn w wp
  have eQ := universal_elementary_positive (show k-1≤n by omega) w wp
  have gap : (1-h)*(n:ℝ)≤((n-k:ℕ):ℝ)+1 := by
    rw [Nat.cast_sub kn]
    linarith only [omitted]
  have nd : 0<((n-k:ℕ):ℝ)+1 := by positivity
  have comp : (n:ℝ)*elementary w k/((((n-k:ℕ):ℝ)+1)*elementary w (k-1)) ≤
      ((n:ℝ)*trialCoefficientAt a 1 k)/(((1-h)*(n:ℝ))*((1-h)*trialCoefficientAt a 1 (k-1))) :=
    div_le_div₀ (mul_nonneg npos.le dn.le) (mul_le_mul_of_nonneg_left eu npos.le)
      (mul_pos (mul_pos ht npos) (mul_pos ht dd)) (mul_le_mul gap el (mul_nonneg ht.le dd.le) nd.le)
  have p0 := div_nonneg (universal_x_nonnegative (Nat.sub_le n k) v vp) npos.le
  apply (universal_C_le_rho (show n-k<n by omega) v vp).trans
  rw [inverse_rho_from_mean hk kn w wp]
  apply (mul_le_mul p comp (div_nonneg (mul_nonneg npos.le eP.le) (mul_nonneg nd.le eQ.le)) (p0.trans p)).trans_eq
  field_simp [ht.ne',npos.ne',dd.ne'] <;> ring

end
end VolumePaper.FixedEnd

