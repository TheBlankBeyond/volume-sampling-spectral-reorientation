import VolumePaper.MultiEndWishartRidgeTrial
import VolumePaper.MultiEndOrder

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

noncomputable def lowSpectralCut {r : ℕ} (v : Fin r→ℝ) (w : ℝ) : Finset (Fin r) :=
  univ.filter (fun i=>v i≤w)

/-- A small ridge trace controls both the number of weak modes and the
unregularized inverse mass of every strong mode. -/
theorem ridge_spectral_cut {r : ℕ} (v : Fin r→ℝ) (vn : ∀i,0≤v i) {w z H : ℝ}
    (wp : 0<w) (zp : 0<z) (small : (∑i,(v i+z)⁻¹)≤H) :
    let I := lowSpectralCut v w
    ((I.card:ℝ)≤(w+z)*H) ∧ (∑i∈Iᶜ,(v i)⁻¹)≤(1+z/w)*H := by
  classical
  let I := lowSpectralCut v w
  have pos (i) : 0<v i+z := add_pos_of_nonneg_of_pos (vn i) zp
  have both (S : Finset (Fin r)) : (∑i∈S,(v i+z)⁻¹)≤H :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _=>(inv_pos.mpr (pos i)).le)).trans small
  constructor
  · have localBound (i : Fin r) (hi : i∈I) : (w+z)⁻¹≤(v i+z)⁻¹ := by
      have h : v i≤w := (mem_filter.mp hi).2
      exact inv_anti₀ (pos i) (by linarith)
    have total := (sum_le_sum localBound).trans (both I)
    simp only [sum_const,nsmul_eq_mul] at total
    rw [mul_comm (w+z)]
    apply (div_le_iff₀ (add_pos wp zp)).mp
    simpa [div_eq_mul_inv,mul_comm] using total
  · have one (i : Fin r) (hi : i∈Iᶜ) : (v i)⁻¹≤(1+z/w)*(v i+z)⁻¹ := by
      have above : w<v i := by simpa [I,lowSpectralCut] using hi
      have p := wp.trans above
      rw [←one_div,←div_eq_mul_inv]
      apply (div_le_div_iff₀ p (pos i)).mpr
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right above.le zp.le]
    have b := sum_le_sum one
    rw [←mul_sum] at b
    exact b.trans (mul_le_mul_of_nonneg_left (both Iᶜ) (by positivity))

theorem gaussian_augmentation_gap {t k : ℕ} (large : 256≤k) (few : 64*t≤k) :
    sqrt (k:ℝ)/2+sqrt t+2*1≤sqrt ((k-t:ℕ):ℝ) := by
  have h : (64:ℝ)*t≤k := by exact_mod_cast few
  have kp : (256:ℝ)≤k := by exact_mod_cast large
  have xt := sq_sqrt (Nat.cast_nonneg t)
  have xk := sq_sqrt (Nat.cast_nonneg k)
  have sn := sqrt_nonneg (t:ℝ)
  have xn := sqrt_nonneg (k:ℝ)
  have d : 16≤sqrt (k:ℝ) := by nlinarith only [xk,xn,kp]
  have m : 8*sqrt (t:ℝ)≤sqrt (k:ℝ) := by nlinarith only [xt,xk,sn,xn,h]
  apply le_trans (show sqrt (k:ℝ)/2+sqrt t+2*1≤3*sqrt k/4 by linarith only [d,m])
  apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr
  rw [Nat.cast_sub (by omega : t≤k)]
  nlinarith only [xk,h,Nat.cast_nonneg (α:=ℝ) t]

#print axioms ridge_spectral_cut
#print axioms gaussian_augmentation_gap
end VolumePaper.MultiEnd

