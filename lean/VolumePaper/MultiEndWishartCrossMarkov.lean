import VolumePaper.MultiEndWishartCrossEnergy
import VolumePaper.MultiEndWishartRidgeTrial
import VolumePaper.MultiEndOrder

namespace VolumePaper.MultiEnd
open Finset Matrix MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators ENNReal

theorem gaussian_cross_energy_integrable {m n t : ℕ} (S : Square m) (P : RMat n t) :
    Integrable (fun C=>((S*C*P)ᵀ*(S*C*P)).trace) (standardArray m n) := by
  change Integrable (fun C : RMat m n=>∑j,∑i,(S*C*P) i j*(S*C*P) i j) _
  apply integrable_finsetSum
  intro j _
  apply integrable_finsetSum
  intro i _
  let v : RMat m n := fun a b=>S i a*P b j
  convert integrable_gaussian_array_energy v using 1
  funext C
  rw [←pow_two]
  congr 1
  simp only [mul_apply,v,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring

theorem gaussian_cross_half_event {m n t : ℕ} (S : Square m) (P : RMat n t) :
    ENNReal.ofReal (1/2)≤standardArray m n
      {C | ((S*C*P)ᵀ*(S*C*P)).trace≤2*(1+(Sᵀ*S).trace*(Pᵀ*P).trace)} := by
  let X (C : RMat m n) := ((S*C*P)ᵀ*(S*C*P)).trace
  let E := (Sᵀ*S).trace*(Pᵀ*P).trace
  let Good := {C | X C≤2*(1+E)}
  let μ := standardArray m n
  have non (C) : 0≤X C := (Matrix.posSemidef_conjTranspose_mul_self (S*C*P)).trace_nonneg
  have mu : (∫C,X C ∂μ)=E := gaussian_cross_energy S P
  have en : 0≤E := mu ▸ integral_nonneg non
  have ig := gaussian_cross_energy_integrable S P
  have mg : MeasurableSet Good := by
    apply measurableSet_le _ measurable_const
    change Measurable (fun C : Fin m→Fin n→ℝ=>((S*(Matrix.of C)*P)ᵀ*(S*(Matrix.of C)*P)).trace)
    simp only [Matrix.trace,diag_apply,mul_apply,transpose_apply]
    fun_prop
  have mark := mul_meas_ge_le_integral_of_nonneg (μ:=μ) (ae_of_all _ non) ig (2*(1+E))
  rw [mu] at mark
  have low := measureReal_mono (μ:=μ) (show Goodᶜ⊆{x | 2*(1+E)≤X x} by intro x hx; change ¬X x≤2*(1+E) at hx; exact (lt_of_not_ge hx).le)
  have prob := measureReal_compl (μ:=μ) mg
  simp only [probReal_univ] at prob
  have upper : μ.real Goodᶜ≤1/2 := by
    apply le_of_mul_le_mul_left (a:=2*(1+E)) _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left low (by positivity : 0≤2*(1+E)),mark]
  have final : 1/2≤μ.real Good := by linarith only [prob,upper]
  change ENNReal.ofReal (1/2)≤μ Good
  exact (ENNReal.ofReal_le_ofReal final).trans_eq (by simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)])

theorem gain_right_inverse {k t : ℕ} (B : RMat t k) {a : ℝ} (ap : 0<a)
    (gain : (B*Bᵀ-a • (1 : Square t)).PosSemidef) :
    ∃P : RMat k t,B*P=1 ∧ (Pᵀ*P).trace≤(t:ℝ)/a := by
  let G := B*Bᵀ
  have pd : (a • (1 : Square t)).PosDef := Matrix.PosDef.one.smul ap
  have sum := pd.add_posSemidef gain
  have pos : G.PosDef := by convert sum using 1; dsimp only [G]; abel
  have unit := (Matrix.isUnit_iff_isUnit_det _).mp pos.isUnit
  let P := Bᵀ*G⁻¹
  have exactP : B*P=1 := by dsimp only [P]; rw [←Matrix.mul_assoc]; exact Matrix.mul_nonsing_inv G unit
  refine ⟨P,exactP,?_⟩
  have tr : Pᵀ*P=G⁻¹ := by
    rw [show Pᵀ=G⁻¹*B by simp [P,G,transpose_nonsing_inv],Matrix.mul_assoc,exactP,Matrix.mul_one]
  rw [tr]
  have bound := (inverse_difference_psd pd pos gain).trace_nonneg
  rw [trace_sub] at bound
  apply (sub_nonneg.mp bound).trans_eq
  letI : Invertible a := invertibleOfNonzero ap.ne'
  rw [Matrix.inv_smul (1 : Square t) a (by simp)]
  simp [Matrix.trace_one,div_eq_mul_inv,mul_comm,invOf_eq_inv]

#print axioms gaussian_cross_half_event
#print axioms gain_right_inverse
end VolumePaper.MultiEnd

