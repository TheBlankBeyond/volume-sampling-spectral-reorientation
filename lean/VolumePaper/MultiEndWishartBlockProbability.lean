import VolumePaper.MultiEndWishartCrossMarkov
import VolumePaper.MultiEndWishartRidgeOrder
import VolumePaper.MultiEndWishartAugmentFloor

namespace VolumePaper.MultiEnd
open Finset Matrix MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators ENNReal

theorem energy_floor_gram {k t : ℕ} {a : ℝ} {B : RMat t k}
    (h : Bᵀ∈arrayEnergyFloor k t a) : (B*Bᵀ-a^2 • (1 : Square t)).PosSemidef := by
  have gr : (B*Bᵀ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose B
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gr.isHermitian.sub (Matrix.PosSemidef.one.smul (sq_nonneg a)).isHermitian)
  intro x
  change 0≤x ⬝ᵥ ((B*Bᵀ-a^2 • (1 : Square t))*ᵥx)
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    ←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose]
  have v := h x
  simp only [dotProduct,pow_two] at v ⊢
  linarith only [v]

theorem continuous_inverse_trace_measurable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [Fintype ι] [DecidableEq ι] (F : X→Matrix ι ι ℝ) (hf : Continuous F) :
    Measurable (fun x=>(F x)⁻¹.trace) := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.trace_smul,smul_eq_mul]
  exact hf.matrix_det.measurable.inv.mul hf.matrix_adjugate.matrix_trace.measurable

noncomputable def augmentedBlocks {t m k : ℕ} (low : Fin t→ℝ) (D : Square m) (B : RMat t k) (C : RMat m k) :=
  fromBlocks (diagonal low) 0 0 (D*Dᵀ)+fromRows B C*(fromRows B C)ᵀ

theorem augmented_blocks_trace_measurable {t m k : ℕ} (low : Fin t→ℝ) (D : Square m) :
    Measurable (fun z : RMat t k×RMat m k=>(augmentedBlocks low D z.1 z.2)⁻¹.trace) := by
  let F (z : (Fin t→Fin k→ℝ)×(Fin m→Fin k→ℝ)) := augmentedBlocks low D (Matrix.of z.1) (Matrix.of z.2)
  apply continuous_inverse_trace_measurable F
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  cases i <;> cases j <;> simp only [F,augmentedBlocks,Matrix.add_apply,fromBlocks_apply₁₁,fromBlocks_apply₂₂,
    fromBlocks_apply₂₁,fromBlocks_apply₁₂,mul_apply,transpose_apply,fromRows,Sum.elim_inl,Sum.elim_inr,Matrix.of_apply] <;> fun_prop

theorem gaussian_augmentation_block_probability {t m s : ℕ} (low : Fin t→ℝ) (ln : ∀i,0≤low i)
    (D S : Square m) (ds : D*S=1) {c a : ℝ} (cp : 0<c) (ap : 0<a) (gap : a+Real.sqrt t+2*c≤Real.sqrt s) :
    (ENNReal.ofReal (1-Real.exp (-(c^2)/2)))^(2*t)*ENNReal.ofReal (1/2)≤
      ((standardArray t (s+t)).prod (standardArray m (s+t))) {z |
        (augmentedBlocks low D z.1 z.2)⁻¹.trace≤2+(Sᵀ*S).trace+(1+2*(Sᵀ*S).trace)*(t/a^2)} := by
  classical
  let k := s+t
  let T := (Sᵀ*S).trace
  let G := Matrix.transpose ⁻¹' arrayEnergyFloor k t a
  have law := transpose_standard_array t k
  have mg := law.measurable (energyFloor_measurable k t a)
  have μG : (ENNReal.ofReal (1-Real.exp (-(c^2)/2)))^(2*t)≤standardArray t k G := by
    rw [show standardArray t k G=standardArray k t (arrayEnergyFloor k t a) from law.measure_preimage (energyFloor_measurable _ _ _).nullMeasurableSet]
    exact gaussian_tall_augmentation_floor cp ap.le gap
  let Q : Set (RMat t k×RMat m k) := {z | (augmentedBlocks low D z.1 z.2)⁻¹.trace≤2+T+(1+2*T)*(t/a^2)}
  have mq : MeasurableSet Q := measurableSet_le (augmented_blocks_trace_measurable _ _) measurable_const
  change _≤((standardArray t k).prod (standardArray m k)) Q
  rw [Measure.prod_apply mq]
  apply (mul_le_mul_right' μG _).trans
  rw [show standardArray t k G*ENNReal.ofReal (1/2)=∫⁻B,G.indicator (fun _=>ENNReal.ofReal (1/2)) B ∂standardArray t k by
    rw [lintegral_indicator mg]; simp [G,mul_comm]]
  apply lintegral_mono
  intro B
  by_cases keep : B∈G
  · rw [Set.indicator_of_mem keep]
    obtain ⟨P,fit,size⟩ := gain_right_inverse B (sq_pos_of_pos ap) (energy_floor_gram keep)
    apply (gaussian_cross_half_event S P).trans
    apply measure_mono
    intro C hc
    have fee := augmented_spectrum_trial low ln D S B C P ds fit
    change ((S*C*P)ᵀ*(S*C*P)).trace≤2*(1+T*(Pᵀ*P).trace) at hc
    change (augmentedBlocks low D B C)⁻¹.trace≤_
    have zn : 0≤T := (Matrix.posSemidef_conjTranspose_mul_self S).trace_nonneg
    apply fee.trans
    linarith only [hc,size,mul_le_mul_of_nonneg_left size zn]
  · rw [Set.indicator_of_notMem keep]
    exact zero_le

#print axioms gaussian_augmentation_block_probability
end VolumePaper.MultiEnd

