import VolumePaper.MultiEndGaussianEnergy

namespace VolumePaper.MultiEnd
open Module Matrix VolumePaper.Model
open scoped BigOperators RealInnerProductSpace

/-- Net-to-operator estimate for both ends of the sample singular spectrum. -/
theorem whitening_from_sphere_net {t N : ℕ}
    (G : EuclideanSpace ℝ (Fin t) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (S : Finset (EuclideanSpace ℝ (Fin t))) (R : ℝ) (r0 : 0≤R)
    (net : ∀v : EuclideanSpace ℝ (Fin t),‖v‖=1 → ∃z∈S,dist v z≤1/64)
    (test : ∀z∈S,R/4≤‖G z‖ ∧ ‖G z‖≤6*R) :
    ∀v,R/8*‖v‖≤‖G v‖ := by
  have near (v z) (hz : dist v z≤1/64) : |‖G v‖-‖G z‖|≤‖G‖/64 := by
    have e := (abs_norm_sub_norm_le (G v) (G z)).trans ((G.map_sub v z) ▸ G.le_opNorm (v-z))
    rw [dist_eq_norm] at hz
    simpa [div_eq_mul_inv] using e.trans (mul_le_mul_of_nonneg_left hz (norm_nonneg G))
  have op : ‖G‖≤6*R+‖G‖/64 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    obtain ⟨z,hz,dist⟩ := net v hv
    have diff := (abs_le.mp (near v z dist)).2
    linarith only [diff,(test z hz).2]
  have unit (v) (hv : ‖v‖=1) : R/8≤‖G v‖ := by
    obtain ⟨z,hz,dist⟩ := net v hv
    have lo := (abs_le.mp (near v z dist)).1
    linarith only [lo,(test z hz).1,op,r0]
  intro v
  by_cases h : v=0
  · simp [h]
  have hp : 0<‖v‖ := norm_pos_iff.mpr h
  have vz : ‖(‖v‖⁻¹:ℝ) • v‖=1 := by simp [norm_smul,inv_mul_cancel₀ hp.ne']
  have u := unit _ vz
  rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div] at u
  exact (le_div_iff₀ hp).mp u

noncomputable def gaussianSamplingOperator {t N : ℕ} (x : Fin N→EuclideanSpace ℝ (Fin t)) :
    EuclideanSpace ℝ (Fin t) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ((rawColumns x)ᵀ.toEuclideanLin).toContinuousLinearMap

theorem gaussianSamplingOperator_energy {t N : ℕ} (x : Fin N→EuclideanSpace ℝ (Fin t))
    (v : EuclideanSpace ℝ (Fin t)) :
    ‖gaussianSamplingOperator x v‖^2=∑i,⟪v,x i⟫^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  congr 1

/-- The all-directions singular floor is exactly the Loewner lower bound
for the physical tall sample Gram. -/
theorem sampling_gram_lower {t N : ℕ} (x : Fin N→EuclideanSpace ℝ (Fin t))
    (lo : ∀v,Real.sqrt t/8*‖v‖≤‖gaussianSamplingOperator x v‖) :
    (rawColumns x*(rawColumns x)ᵀ-((t:ℝ)/64) • (1 : Square t)).PosSemidef := by
  let M := rawColumns x
  have gr : (M*Mᵀ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose M
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (gr.isHermitian.sub (Matrix.PosSemidef.one.smul (show (0:ℝ)≤t/64 by positivity)).isHermitian)
  intro v
  change 0≤v ⬝ᵥ ((M*Mᵀ-((t:ℝ)/64) • (1 : Square t))*ᵥv)
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    ←mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose]
  let z := WithLp.toLp 2 v
  have a := pow_le_pow_left₀ (by positivity : 0≤Real.sqrt (t:ℝ)/8*‖z‖) (lo z) 2
  have sqG : ‖gaussianSamplingOperator x z‖^2=(Mᵀ*ᵥv) ⬝ᵥ (Mᵀ*ᵥv) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct,pow_two]
    rfl
  have sqz : ‖z‖^2=v ⬝ᵥ v := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [z,dotProduct,pow_two]
  rw [mul_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg t),sqG,sqz] at a
  linarith

#print axioms whitening_from_sphere_net
#print axioms sampling_gram_lower
end VolumePaper.MultiEnd
