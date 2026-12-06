import VolumePaper.FixedEndEffectiveCuts
import VolumePaper.FixedEndInverseScale
import VolumePaper.FixedEndDirectInfimum

namespace VolumePaper.FixedEnd
open Matrix Finset MvPolynomial VolumePaper.Model VolumePaper.Design
open scoped BigOperators Classical
noncomputable section

/-- The polynomial k![z^k] exp(z)∏(1+aᵢz) has integer coefficients. -/
def unitCoefficientPolynomial (r k : ℕ) : MvPolynomial (Fin r) ℤ :=
  ∑ j∈(range (r+1)).filter (fun j => j≤k),
    (k.descFactorial j:MvPolynomial (Fin r) ℤ)*
      ∑ I∈(univ : Finset (Fin r)).powersetCard j,∏ i∈I,X i

def unitCoefficientValue {r : ℕ} (a : Fin r → ℝ) (k : ℕ) : ℝ :=
  eval₂Hom (Int.castRingHom ℝ) a (unitCoefficientPolynomial r k)

theorem unit_coefficient_polynomial {r : ℕ} (a : Fin r → ℝ) (k : ℕ) :
    unitCoefficientValue a k=(k.factorial:ℝ)*trialCoefficientAt a 1 k := by
  unfold unitCoefficientValue unitCoefficientPolynomial trialCoefficientAt
  rw [map_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have ord := (mem_filter.mp hj).2
  have eq : ((k-j).factorial:ℝ)*(k.descFactorial j:ℝ)=(k.factorial:ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial ord
  simp only [map_mul,map_natCast,map_sum,map_prod,eval₂Hom_X',one_pow,elementary]
  rw [←eq]
  field_simp <;> ring

/-- All scalar coefficients in the unit-dust trial are positive polynomial
ratios. The inverse head matrix B is any entrywise nonnegative square root,
and d is characterized by the equations aᵢdᵢ=1. -/
theorem unit_polynomial_trial_formulas {r k : ℕ} (hk : 0<k) (a : Fin r → ℝ) (ha : ∀ j,0<a j)
    (d b : Fin r → ℝ) (hd : ∀ i,a i*d i=1) (hb : ∀ i,0≤b i ∧ (b i)^2=a i) :
    directTrial a k=(1+(extendedDesign k (diagonal d)).toReal)*unitCoefficientValue a k /
      unitCoefficientValue a (k+1) ∧
    inverseTrialAt a 1 k=inverseGame k 1 (diagonal b)*unitCoefficientValue a k /
      ((k:ℝ)*unitCoefficientValue a (k-1)) := by
  have ds : (fun j => (a j)⁻¹)=d := by
    funext j
    exact inv_eq_of_mul_eq_one_right (hd j)
  have bs : (fun j => Real.sqrt (a j))=b := by
    funext j
    rw [←(hb j).2,Real.sqrt_sq (hb j).1]
  have facj j : ((j:ℕ).factorial:ℝ)≠0 := by positivity
  have Dpos j := (trial_coefficient_positive a ha 1 one_pos j).ne'
  constructor
  · simp only [directTrial,ds,unit_coefficient_polynomial,←trial_coefficient_unit a, Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp [(facj k),Dpos (k+1),show (k:ℝ)+1≠0 by positivity] <;> ring
  · simp only [inverseTrialAt,one_smul,bs,unit_coefficient_polynomial]
    obtain ⟨j,ej⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    subst k
    simp only [Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    field_simp [(facj j),Dpos j,show (j:ℝ)+1≠0 by positivity] <;> ring

end
end VolumePaper.FixedEnd

