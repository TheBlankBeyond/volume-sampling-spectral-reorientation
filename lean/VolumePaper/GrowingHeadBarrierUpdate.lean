import VolumePaper.GrowingHeadRankOne
import VolumePaper.GrowingHeadBarrierScalar

namespace VolumePaper.ExpansionSpectralMean
open Matrix VolumePaper.Model
noncomputable section

/-- The matrix updates made by one common reciprocal step. `D` and `R`
are the positive gaps after moving each barrier and before updating the
common row weight. `h` and `e` are the positive potential changes caused
solely by those moves. -/
theorem joint_barrier_matrix_update {k m : ℕ} (D : Square k) (R P : Square m)
    (hD : D.PosDef) (hR : R.PosDef) (hP : P.PosDef)
    (u : Fin k → ℝ) (v : Fin m → ℝ) {a h e : ℝ} (ha : 0<a)
    (hh : 0<h) (he : 0<e)
    (lo : a ≤ ((D⁻¹ *ᵥ u) ⬝ᵥ (D⁻¹ *ᵥ u))/h-u ⬝ᵥ (D⁻¹*ᵥ u))
    (hi : v ⬝ᵥ (R⁻¹*ᵥ v) + ((R⁻¹*ᵥ v) ⬝ᵥ (P*ᵥ (R⁻¹*ᵥ v)))/e≤a) :
    let D' := D+a⁻¹ • vecMulVec u u
    let R' := R-a⁻¹ • vecMulVec v v
    D'.PosDef ∧ R'.PosDef ∧ D'⁻¹.trace≤D⁻¹.trace-h ∧
      (P*R'⁻¹).trace≤(P*R⁻¹).trace+e := by
  dsimp only
  let w := D⁻¹*ᵥ u
  let z := R⁻¹*ᵥ v
  let dh := u ⬝ᵥ w
  let dt := v ⬝ᵥ z
  let gh := w ⬝ᵥ w
  let gt := z ⬝ᵥ (P*ᵥ z)
  have dh0 : 0≤dh := by
    simpa only [dh,w,star_trivial] using hD.inv.posSemidef.dotProduct_mulVec_nonneg u
  have ghD : 0<a+dh := add_pos_of_pos_of_nonneg ha dh0
  have cap : dt<a := by
    by_cases vz : v=0
    · simpa [dt,z,vz] using ha
    · have znz : z≠0 := by
        intro zz
        have hw : R*ᵥ z=v := by
          change R*ᵥ (R⁻¹*ᵥ v)=v
          rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR.det_pos.ne'),one_mulVec]
        rw [zz,mulVec_zero] at hw
        exact vz hw.symm
      have p : 0<gt := by simpa only [gt,star_trivial] using hP.dotProduct_mulVec_pos znz
      exact (lt_add_of_pos_right dt (div_pos p he)).trans_le hi
  obtain ⟨lower,upper⟩ := joint_resolvent_budget ha dh0 hh he lo hi cap
  have upden : 0<1-a⁻¹*dt := by
    rw [inv_mul_eq_div]
    exact sub_pos.mpr ((div_lt_one ha).mpr cap)
  have hd : 0<1+a⁻¹*dh := by positivity
  have pd1 := hD.add_posSemidef ((VolumePaper.Design.rankOne_posSemidef u).smul (inv_nonneg.mpr ha.le))
  have pd2 := resolvent_downdate_posDef R hR v (inv_nonneg.mpr ha.le)
    (lt_of_sub_pos upden)
  refine ⟨pd1,pd2,?_,?_⟩
  · have formula := weighted_signed_resolvent D 1 hD u a⁻¹ hd.ne'
    simp only [Matrix.one_mul,Matrix.one_mulVec] at formula
    change (D+a⁻¹ • vecMulVec u u)⁻¹.trace = D⁻¹.trace - a⁻¹/(1+a⁻¹*dh)*gh at formula
    rw [formula,show a⁻¹/(1+a⁻¹*dh)=1/(a+dh) by field_simp [ha.ne',hd.ne',ghD.ne']]
    change h≤gh/(a+dh) at lower
    rw [one_div_mul_eq_div]
    linarith only [lower]
  · have nz : 1+(-a⁻¹)*dt≠0 := by linarith only [upden]
    have formula := weighted_signed_resolvent R P hR v (-a⁻¹) nz
    rw [neg_smul,←sub_eq_add_neg] at formula
    change (P*(R-a⁻¹ • vecMulVec v v)⁻¹).trace =
      (P*R⁻¹).trace - (-a⁻¹)/(1+(-a⁻¹)*dt)*gt at formula
    have den : 1+(-a⁻¹)*dt=(a-dt)/a := by field_simp [ha.ne'] <;> ring
    rw [formula,den,div_div_eq_mul_div,neg_mul,inv_mul_cancel₀ ha.ne',neg_div]
    rw [neg_mul,sub_neg_eq_add,one_div_mul_eq_div]
    change gt/(a-dt)≤e at upper
    linarith only [upper]

#print axioms joint_barrier_matrix_update

end
end VolumePaper.ExpansionSpectralMean
