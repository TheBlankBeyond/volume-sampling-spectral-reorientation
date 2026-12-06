import VolumePaper.FixedEndEffectiveOnset
import VolumePaper.FixedEndEffectiveBoundedCuts

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators Classical
noncomputable section

/-- Each denominator here is a positive integer fixed by the finite input. -/
def normalizedUnitCoefficient {r : ℕ} (a : Fin r → ℝ) (j : ℕ) : ℝ :=
  unitCoefficientValue a j/(j.factorial:ℝ)

theorem normalized_unit_coefficient_eq {r : ℕ} (a : Fin r → ℝ) (j : ℕ) :
    normalizedUnitCoefficient a j=trialCoefficientAt a 1 j := by
  rw [normalizedUnitCoefficient,unit_coefficient_polynomial]
  field_simp

/-- Explicit finite polynomial tests for an actual simultaneous physical
threshold. The reciprocals of heads and the inverse signal square roots are
real variables constrained by quadratic equations. -/
def polynomialPhysicalTest {r : ℕ} (k n : ℕ) (a : Fin r → ℝ) (c d : ℝ) : Prop :=
  r<n ∧ k<n ∧ (r+1).choose 2<n ∧
    ∃ (v b : Fin r → ℝ) (h T U : ℝ), (∀ i,a i*v i=1) ∧ (∀ i,0≤b i ∧ (b i)^2=a i) ∧
    0<h ∧ h<1 ∧ (r:ℝ)≤h*(n-r:ℕ) ∧ (∀ i,1≤h*(n-r:ℕ)*a i) ∧ ((k:ℝ)-1≤h*n) ∧
    (∀ j∈({k+1,k-1} : Finset ℕ),(if 2≤j then normalizedUnitCoefficient a (j-2)/2 else 0)≤
      h*(n-r:ℕ)*normalizedUnitCoefficient a j) ∧
    (let t := 1-(((r+1).choose 2:ℕ):ℝ)/n
     frameTrialCut (k:=k) n 1 (diagonal v) (t*T) directScorePolynomial ∧
     frameTrialCut (k:=k) n 1 (diagonal b) (t*U) inverseScorePolynomial) ∧
    (1+(1+h)*T)*normalizedUnitCoefficient a k<c*(((k:ℝ)+1)*((1-h)*normalizedUnitCoefficient a (k+1))) ∧
    U*normalizedUnitCoefficient a k<d*((1-h)^3*normalizedUnitCoefficient a (k-1))

theorem polynomial_physical_test_iff {r k : ℕ} (n : ℕ) (a : Fin r → ℝ) (ha : ∀ i,0<a i) (c d : ℝ) :
    polynomialPhysicalTest k n a c d ↔ physicalOnsetTest (k:=k) a n c d := by
  let v := fun i => (a i)⁻¹
  let b := fun i => Real.sqrt (a i)
  let D := (diagonal a)⁻¹
  let B := diagonal b
  have dv : diagonal v=D := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal,←diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (ha i).ne'
  have vp i : a i*v i=1 := mul_inv_cancel₀ (ha i).ne'
  have bp i : 0≤b i ∧ (b i)^2=a i := ⟨Real.sqrt_nonneg _,Real.sq_sqrt (ha i).le⟩
  have dp : D.PosDef := (posDef_diagonal_iff.mpr ha).inv
  have tests (rn : r<n) (kn : k<n) (T U : ℝ) :
      (frameTrialCut (k:=k) n 1 (diagonal v) T directScorePolynomial ∧
        frameTrialCut (k:=k) n 1 B U inverseScorePolynomial) ↔
      (finiteVirtualValue n (directRidge (k:=k) D)<T ∧
        finiteVirtualValue n (inverseRidge (k:=k) 1 B)<U) := by
    rw [dv]
    exact and_congr (finite_game_polynomial_cuts rn.le kn.le D B dp 1 one_pos T).1.symm
      (finite_game_polynomial_cuts rn.le kn.le D B dp 1 one_pos U).2.symm
  have pos j := trial_coefficient_positive a ha 1 one_pos j
  simp only [polynomialPhysicalTest,physicalOnsetTest,normalized_unit_coefficient_eq,flat_coefficient_error_formula,
    directPhysicalCap,inversePhysicalCap]
  constructor
  · rintro ⟨rn,kn,room,x,z,h,T,U,hx,hz,hp,h1,dim,sm,miss,cf,game,w,y⟩
    have ex : x=v := funext (fun j => (inv_eq_of_mul_eq_one_right (hx j)).symm)
    have ez : z=b := funext (fun j => by dsimp [b]; rw [←(hz j).2,Real.sqrt_sq (hz j).1])
    subst x
    subst z
    refine ⟨rn,kn,room,h,T,U,hp,h1,dim,sm,miss,cf,(tests rn kn _ _).mp game,?_,?_⟩
    · exact (div_lt_iff₀ (mul_pos (by positivity) (mul_pos (sub_pos.mpr h1) (pos (k+1))))).mpr w
    · exact (div_lt_iff₀ (mul_pos (pow_pos (sub_pos.mpr h1) 3) (pos (k-1)))).mpr y
  · rintro ⟨rn,kn,room,h,T,U,hp,h1,dim,sm,miss,cf,game,w,y⟩
    refine ⟨rn,kn,room,v,b,h,T,U,vp,bp,hp,h1,dim,sm,miss,cf,(tests rn kn _ _).mpr game,?_,?_⟩
    · exact (div_lt_iff₀ (mul_pos (by positivity) (mul_pos (sub_pos.mpr h1) (pos (k+1))))).mp w
    · exact (div_lt_iff₀ (mul_pos (pow_pos (sub_pos.mpr h1) 3) (pos (k-1)))).mp y

end
end VolumePaper.FixedEnd

