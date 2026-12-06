import VolumePaper.MatchedFiniteTest
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace VolumePaper.MatchedRay
open VolumePaper.Model

noncomputable def finiteContrast (d q : ℕ) (p : ℝ) : ℝ :=
  ((q:ℝ)*(d:ℝ)^(p-1))⁻¹

theorem finiteContrast_scaling {d q : ℕ} (hd : 1≤d) (hq : d≤q)
    {p : ℝ} (hp : 1<p) (hp' : p<2) :
    let t := finiteContrast d q p
    0<t ∧ t≤1 ∧ (q:ℝ)*t≤1 ∧ 1≤(d:ℝ)*q*t ∧
      Real.sqrt ((d:ℝ)*q*t) * (d:ℝ)^(p/2-1) = 1 := by
  let t := finiteContrast d q p
  let D := (d:ℝ)
  let Q := (q:ℝ)
  have hD : 1≤D := by dsimp [D]; exact_mod_cast hd
  have hQ : 1≤Q := by dsimp [Q]; exact_mod_cast (by omega : 1≤q)
  have hpD : 0<D := by linarith
  have hpQ : 0<Q := by linarith
  have hQtx : Q*t = D^(1-p) := by
    rw [show (1-p) = -(p-1) by ring, Real.rpow_neg hpD.le]
    change Q*(Q*D^(p-1))⁻¹ = _
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hpQ.ne', one_mul]
  have hDt : D*Q*t = D^(2-p) := by
    rw [mul_assoc, hQtx, show 2-p = 1+(1-p) by ring, Real.rpow_add hpD, Real.rpow_one]
  have hQt : Q*t ≤ 1 := by
    rw [hQtx]
    exact Real.rpow_le_one_of_one_le_of_nonpos hD (by linarith)
  have htp : 0<t := inv_pos.mpr (mul_pos hpQ (Real.rpow_pos_of_pos hpD _))
  have ht1 : t≤1 := (le_mul_of_one_le_left htp.le hQ).trans hQt
  change 0<t ∧ t≤1 ∧ Q*t≤1 ∧ 1≤D*Q*t ∧ Real.sqrt (D*Q*t)*D^(p/2-1)=1
  refine ⟨htp, ht1, hQt, ?_, ?_⟩
  · rw [hDt]
    exact Real.one_le_rpow hD (by linarith)
  · rw [hDt, Real.sqrt_eq_rpow, ← Real.rpow_mul hpD.le, ← Real.rpow_add hpD,
      show (2-p)*(1/(2:ℝ))+(p/2-1)=0 by ring, Real.rpow_zero]

theorem omission_finiteContrast_test {n d q : ℕ} (hn : d+q=n) (hd : 1≤d) (hq : d≤q)
    (e : Fin d ↪ Fin n) {p : ℝ} (hp : 1<p) (hp' : p<2) :
    let t := finiteContrast d q p
    let z := rho (matchedSpectrum e t) q / (d:ℝ)^(p/2-1)
    0≤z ∧ z≤8*(t*B n d) ∧ t*B n d≤8*z+8*z^2 := by
  dsimp only
  obtain ⟨ht,ht1,hqt,hs,hscale⟩ := finiteContrast_scaling hd hq hp hp'
  have H := matched_finite_test hn hd hq e ht ht1 hqt hs
  dsimp only at H
  have hh : 0<(d:ℝ)^(p/2-1) := Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0<d)) _
  have he := (eq_div_iff hh.ne').2 hscale
  rw [he, one_div] at H
  have swap : ((d:ℝ)^(p/2-1))⁻¹ * rho (matchedSpectrum e (finiteContrast d q p)) q =
      rho (matchedSpectrum e (finiteContrast d q p)) q / (d:ℝ)^(p/2-1) := by
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  rwa [swap] at H

noncomputable def balancedSpectrum (d : ℕ) (p : ℝ) : Fin (d+d) → ℝ :=
  matchedSpectrum (Fin.castLEEmb (Nat.le_add_right d d)) (finiteContrast d d p)

/-- Both directions of the finite-contrast test on the balanced aspect.
The statement uses eventual inequalities with positive constants. -/
theorem balanced_finiteContrast_equivalence {p : ℝ} (hp : 1<p) (hp' : p<2) :
    (∃ A : ℝ, 0<A ∧ ∃ d₀ : ℕ, ∀ d≥d₀, B (d+d) d ≤ A*(d:ℝ)^p) ↔
    (∃ A : ℝ, 0<A ∧ ∃ d₀ : ℕ,
      ∀ d≥d₀, rho (balancedSpectrum d p) d ≤ A*(d:ℝ)^(p/2-1)) := by
  have H (d : ℕ) (hd : 1≤d) :=
    omission_finiteContrast_test (n := d+d) (q := d) rfl hd (le_refl d)
      (Fin.castLEEmb (Nat.le_add_right d d)) hp hp'
  have scale (d : ℕ) (hd : 1≤d) : finiteContrast d d p = ((d:ℝ)^p)⁻¹ := by
    have hD : (0:ℝ)<d := by exact_mod_cast (by omega : 0<d)
    unfold finiteContrast
    congr 1
    calc
      _ = (d:ℝ)^(1+(p-1)) := by rw [Real.rpow_add hD, Real.rpow_one]
      _ = _ := by congr 1; ring
  constructor
  · rintro ⟨A,hA,d₀,hbound⟩
    refine ⟨8*A, by positivity, max 1 d₀, ?_⟩
    intro d hd
    have hd1 : 1≤d := (le_max_left 1 d₀).trans hd
    have hd0 : d₀≤d := (le_max_right 1 d₀).trans hd
    have E := H d hd1
    dsimp only at E
    have hD : (0:ℝ)<d := by exact_mod_cast (by omega : 0<d)
    have hP : 0 < (d:ℝ)^p := Real.rpow_pos_of_pos hD _
    have hR : 0 < (d:ℝ)^(p/2-1) := Real.rpow_pos_of_pos hD _
    have hb : finiteContrast d d p * B (d+d) d ≤ A := by
      rw [scale d hd1, ← div_eq_inv_mul]
      exact (div_le_iff₀ hP).2 (hbound d hd0)
    exact (div_le_iff₀ hR).1 (E.2.1.trans (mul_le_mul_of_nonneg_left hb (by norm_num)))
  · rintro ⟨A,hA,d₀,hbound⟩
    refine ⟨8*A+8*A^2, by positivity, max 1 d₀, ?_⟩
    intro d hd
    have hd1 : 1≤d := (le_max_left 1 d₀).trans hd
    have hd0 : d₀≤d := (le_max_right 1 d₀).trans hd
    have E := H d hd1
    dsimp only at E
    let z := rho (balancedSpectrum d p) d / (d:ℝ)^(p/2-1)
    have hD : (0:ℝ)<d := by exact_mod_cast (by omega : 0<d)
    have hP : 0 < (d:ℝ)^p := Real.rpow_pos_of_pos hD _
    have hR : 0 < (d:ℝ)^(p/2-1) := Real.rpow_pos_of_pos hD _
    have hle : z≤A := (div_le_iff₀ hR).2 (hbound d hd0)
    change 0≤z ∧ _ ∧ finiteContrast d d p * B (d+d) d ≤ 8*z+8*z^2 at E
    have hsq := pow_le_pow_left₀ E.1 hle 2
    have hgoal : finiteContrast d d p * B (d+d) d ≤ 8*A+8*A^2 := by
      linarith only [E.2.2, hle, hsq]
    rw [scale d hd1, ← div_eq_inv_mul] at hgoal
    exact (div_le_iff₀ hP).1 hgoal

end VolumePaper.MatchedRay
