import VolumePaper.MultiEndGaussianBidiagonalWhitening
import VolumePaper.MultiEndGaussianSharpCounts
import VolumePaper.MultiEndGaussianOperator

namespace VolumePaper.MultiEnd
open Module Matrix Finset Real MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators ENNReal

/-- Convert an all-directions singular-value lower bound into strict Gram
dominance at any slightly lower coefficient. -/
theorem energy_strict_gram {n r : ℕ} {a d : ℝ} (M : RMat n r)
    (guard : M∈arrayEnergyFloor n r a) (gap : d<a^2) :
    (Mᵀ*M-d • (1 : Square r)).PosDef := by
  have base : (Mᵀ*M-a^2 • (1 : Square r)).PosSemidef := by
    have gr : (Mᵀ*M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (gr.isHermitian.sub (Matrix.PosSemidef.one.smul (sq_nonneg a)).isHermitian)
    intro x
    change 0≤x ⬝ᵥ ((Mᵀ*M-a^2 • (1 : Square r))*ᵥx)
    rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
      ←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,transpose_transpose]
    simpa only [dotProduct,pow_two,sub_nonneg] using guard x
  have plus := (Matrix.PosDef.one.smul (sub_pos.mpr gap)).add_posSemidef base
  convert plus using 1
  rw [sub_smul]
  abel

/-- In the Euclidean-row representation used by the physical problem,
the bidiagonal lower bound controls an explicit measurable whitening set. -/
theorem sharp_whitening_event {t : ℕ} (tp : 0<t) {c : ℝ} (cp : 0<c) (room : 40*c≤sqrt t) :
    let μ := Measure.pi (fun _ : Fin (4*t) => stdGaussian (EuclideanSpace ℝ (Fin t)))
    ∃S : Set (Fin (4*t)→EuclideanSpace ℝ (Fin t)), MeasurableSet S ∧
      (1-exp (-(c^2)/2))^(2*t)≤μ.real S ∧
      ∀x∈S,(rawColumns x*(rawColumns x)ᵀ-((9/10:ℝ)*t) • (1 : Square t)).PosDef := by
  let a := sqrt (t:ℝ)-2*c
  let μ := Measure.pi (fun _ : Fin (4*t) => stdGaussian (EuclideanSpace ℝ (Fin t)))
  let arr (x : Fin (4*t)→EuclideanSpace ℝ (Fin t)) : RMat (4*t) t := fun i=>WithLp.ofLp (x i)
  let S := arr ⁻¹' arrayEnergyFloor (4*t) t a
  have cm : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin t→ℝ)) (standardCoordinates t)
      (stdGaussian (EuclideanSpace ℝ (Fin t))) := ⟨by fun_prop,map_pi_eq_stdGaussian⟩
  have law : MeasurePreserving arr μ (standardArray (4*t) t) :=
    measurePreserving_pi _ _ (fun _ => cm.symm)
  have mS := energyFloor_measurable (4*t) t a
  have a0 : 0≤a := by dsimp [a]; linarith only [room,cp]
  have bound := gaussian_lower_singular_probability tp cp a0
  change _≤standardArray (4*t) t (arrayEnergyFloor (4*t) t a) at bound
  rw [←law.measure_preimage mS.nullMeasurableSet] at bound
  have bp : 0≤1-exp (-(c^2)/2) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg c]))
  have low := ENNReal.toReal_mono (measure_ne_top _ _) bound
  change _≤μ.real S at low
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal bp] at low
  refine ⟨S,law.measurable mS,low,?_⟩
  intro x hx
  have nz : 0<(t:ℝ) := by exact_mod_cast tp
  have q := Real.sq_sqrt nz.le
  have suffix : 19/20*sqrt (t:ℝ)≤a := by dsimp [a]; linarith only [room]
  have square := pow_le_pow_left₀ (by positivity : 0≤19/20*sqrt (t:ℝ)) suffix 2
  have delta : (9/10:ℝ)*t<a^2 := by nlinarith only [square,q,nz]
  exact energy_strict_gram (arr x) hx delta

theorem first_whitening_exception {t : ℕ} (ht : 1600≤t) :
    let μ := Measure.pi (fun _ : Fin (4*t)=>stdGaussian (EuclideanSpace ℝ (Fin t)))
    ∃ W : Set (Fin (4*t)→EuclideanSpace ℝ (Fin t)),MeasurableSet W ∧ μ.real W+exp (-2*t)<1 ∧
      ∀x∉W,(rawColumns x*(rawColumns x)ᵀ-((9/10:ℝ)*t) • (1 : Square t)).PosDef := by
  let μ := Measure.pi (fun _ : Fin (4*t)=>stdGaussian (EuclideanSpace ℝ (Fin t)))
  have size : 40*(1:ℝ)≤sqrt (t:ℝ) := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg t)).mpr (by exact_mod_cast (by omega : (40*1)^2≤t))
  obtain ⟨S,ms,prob,cost⟩ := sharp_whitening_event (by omega : 0<t) (by norm_num : (0:ℝ)<1) size
  refine ⟨Sᶜ,ms.compl,?_,fun x hx => cost x (by simpa using hx)⟩
  norm_num only [one_pow] at prob
  have pp := pow_lt_pow_left₀ chi_joint_rates.1 (Real.exp_pos _).le (by omega : 2*t≠0)
  rw [←Real.exp_nat_mul] at pp
  have cm := measureReal_compl (μ:=μ) ms
  rw [measureReal_univ_eq_one] at cm
  change _≤μ.real S at prob
  push_cast at pp
  rw [show 2*(t:ℝ)*(-1) = -2*t by ring] at pp
  linarith only [prob,pp,cm]

theorem nested_whitening_exception {t : ℕ} (ht : 6400≤t) :
    let μ := Measure.pi (fun _ : Fin (4*t)=>stdGaussian (EuclideanSpace ℝ (Fin t)))
    ∃ W : Set (Fin (4*t)→EuclideanSpace ℝ (Fin t)),MeasurableSet W ∧ μ.real W+exp (-(t:ℝ)/2)<1 ∧
      ∀x∉W,(rawColumns x*(rawColumns x)ᵀ-((9/10:ℝ)*t) • (1 : Square t)).PosDef := by
  let μ := Measure.pi (fun _ : Fin (4*t)=>stdGaussian (EuclideanSpace ℝ (Fin t)))
  have size : 40*(2:ℝ)≤sqrt (t:ℝ) := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg t)).mpr (by exact_mod_cast (by omega : (40*2)^2≤t))
  obtain ⟨S,ms,prob,cost⟩ := sharp_whitening_event (by omega : 0<t) (by norm_num : (0:ℝ)<2) size
  refine ⟨Sᶜ,ms.compl,?_,fun x hx => cost x (by simpa using hx)⟩
  norm_num only [show -(2:ℝ)^2/2 = -2 by norm_num] at prob
  have pp := pow_lt_pow_left₀ chi_joint_rates.2 (Real.exp_pos _).le (by omega : 2*t≠0)
  rw [←Real.exp_nat_mul] at pp
  have cm := measureReal_compl (μ:=μ) ms
  rw [measureReal_univ_eq_one] at cm
  change _≤μ.real S at prob
  push_cast at pp
  rw [show 2*(t:ℝ)*(-1/4) = -(t:ℝ)/2 by ring] at pp
  linarith only [prob,pp,cm]

#print axioms first_whitening_exception
#print axioms nested_whitening_exception
end VolumePaper.MultiEnd
