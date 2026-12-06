import VolumePaper.FixedEndInverseDustError
import VolumePaper.FixedEndInverseFlatMean

namespace VolumePaper.FixedEnd
open Finset VolumePaper.Model VolumeGeneral
open scoped BigOperators
noncomputable section

/-- A fixed head polynomial coefficient controlling a flat-tail collision
at every positive dimension. Negative coefficient indices contribute zero. -/
def flatCoefficientError {r : ℕ} (a : Fin r → ℝ) (j : ℕ) : ℝ :=
  headProduct (List.ofFn a) (poissonCoefficient 1) ((j:ℤ)-2)/2

theorem effective_flat_coefficient {r b : ℕ} (hb : 0<b) (a : Fin r → ℝ) (ha : ∀ i,0<a i) (j : ℕ) :
    let D := trialCoefficientAt a 1 j
    let E := elementary (inverseFlatSpectrum a b 1) j
    0≤D-E ∧ D-E≤flatCoefficientError a j/(b:ℝ) := by
  let w : Fin b → ℝ := fun _ => (b:ℝ)⁻¹
  have bp : 0<(b:ℝ) := by exact_mod_cast hb
  have pos : ∀ i, 0≤w i := fun _ => (inv_pos.mpr bp).le
  have sum : (∑ i,w i)=1 := by simp [w,bp.ne']
  have squares : (∑ i,(w i)^2)=(b:ℝ)⁻¹ := by
    simp only [w,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_two,←mul_assoc,mul_inv_cancel₀ bp.ne',one_mul]
  have head : ∀ u∈List.ofFn a,0≤u := by
    intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact (ha i).le
  have l : List.ofFn a++List.ofFn w=List.ofFn (inverseFlatSpectrum a b 1) := by
    rw [List.ofFn_add]
    congr 1
    · apply congrArg List.ofFn
      funext i
      change a i=Fin.addCases a (fun _ : Fin b => 1/(b:ℝ)) (Fin.castAdd b i)
      rw [Fin.addCases_left]
    · apply congrArg List.ofFn
      funext i
      simp [inverseFlatSpectrum,w,one_div]
  have defc := inverse_head_dust_coefficient_defect w pos 0 le_rfl (List.ofFn a) head (j:ℤ)
  simp only [sum,add_zero,squares,l,universal_esp_ofFn,trial_head_product,zero_mul,zero_add] at defc
  exact ⟨defc.1,defc.2.trans_eq (by unfold flatCoefficientError; ring)⟩

theorem flat_coefficient_error_formula {r : ℕ} (a : Fin r → ℝ) (j : ℕ) :
    flatCoefficientError a j=(if 2≤j then trialCoefficientAt a 1 (j-2)/2 else 0) := by
  unfold flatCoefficientError
  by_cases h : 2≤j
  · rw [if_pos h,show (j:ℤ)-2=((j-2:ℕ):ℤ) by omega,trial_head_product]
  · rw [if_neg h]
    have zero (H : List ℝ) (i : ℤ) (hi : i<0) : headProduct H (poissonCoefficient 1) i=0 := by
      induction H generalizing i with
      | nil => simp [headProduct,poissonCoefficient,hi]
      | cons x xs ih => simp [headProduct,ih i hi,ih (i-1) (by omega)]
    simp [zero (List.ofFn a) ((j:ℤ)-2) (by omega)]

end
end VolumePaper.FixedEnd

