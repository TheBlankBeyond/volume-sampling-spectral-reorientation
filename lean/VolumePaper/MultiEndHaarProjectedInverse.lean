import VolumePaper.MultiEndHaarInverseChi
import VolumePaper.MultiEndGaussianRawWitness

namespace VolumePaper.MultiEnd
open Matrix Module Finset Real MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators

theorem projected_energy_le_column_distance {q n : ℕ} (a : Fin q→EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    let K := Submodule.span ℝ (Set.range a)
    ‖Kᗮ.orthogonalProjection x‖^2≤columnDistanceSq (rawColumns (Fin.cons x a)) 0 := by
  let K := Submodule.span ℝ (Set.range a)
  let M := rawColumns (Fin.cons x a)
  change ‖Kᗮ.orthogonalProjection x‖^2≤sInf {h | ∃ c : Fin (q+1)→ℝ,c 0=1 ∧ h=(M*ᵥc) ⬝ᵥ (M*ᵥc)}
  apply le_csInf (s:={h | ∃ c : Fin (q+1)→ℝ,c 0=1 ∧ h=(M*ᵥc) ⬝ᵥ (M*ᵥc)}) ⟨_,Pi.single 0 1,by simp,rfl⟩
  rintro _ ⟨c,hc,rfl⟩
  let F : Fin (q+1)→EuclideanSpace ℝ (Fin n) := Fin.cons x a
  let v := ∑i,c i • F i
  have project : Kᗮ.orthogonalProjection v=Kᗮ.orthogonalProjection x := by
    dsimp only [v,F]
    rw [Fin.sum_univ_succ,Fin.cons_zero,hc,one_smul,map_add,map_sum]
    have zero (j : Fin q) : Kᗮ.orthogonalProjection (a j)=0 :=
      K.orthogonalProjection_orthogonal_apply_eq_zero (Submodule.subset_span ⟨j,rfl⟩)
    simp only [Fin.cons_succ,map_smul,zero,smul_zero,Finset.sum_const_zero,add_zero]
  have bound := Kᗮ.norm_orthogonalProjection_apply_le v
  rw [project] at bound
  apply (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans_eq
  have coords (j : Fin n) : v j=(M*ᵥc) j := by
    let L := PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin n=>ℝ) j
    change L (∑i,c i • F i)=_
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    exact sum_congr rfl (fun i _ => mul_comm _ _)
  rw [EuclideanSpace.real_norm_sq_eq v]
  simp only [coords,pow_two,dotProduct]

/-- A column of the physical inverse Wishart matrix is bounded through
the independent Gaussian projected off all other columns. -/
theorem inverse_gram_diagonal_le_projected {q n : ℕ} (a : Fin q→EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (away : x∉Submodule.span ℝ (Set.range a)) :
    let K := Submodule.span ℝ (Set.range a)
    let M := rawColumns (Fin.cons x a)
    (Mᵀ*M)⁻¹ 0 0 ≤ (‖Kᗮ.orthogonalProjection x‖^2)⁻¹ := by
  let K := Submodule.span ℝ (Set.range a)
  let M := rawColumns (Fin.cons x a)
  have proj : Kᗮ.orthogonalProjection x≠0 := by
    intro zero
    exact away (by simpa using Kᗮ.orthogonalProjection_eq_zero_iff.mp zero)
  have ps : (Mᵀ*M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  by_cases det : (Mᵀ*M).det=0
  · simp [M,Matrix.nonsing_inv_apply_not_isUnit _ (show ¬IsUnit (Mᵀ*M).det by simp [det])]
  · have pd := ps.posDef_iff_det_ne_zero.mpr det
    have floor := projected_energy_le_column_distance a x
    change ‖Kᗮ.orthogonalProjection x‖^2≤columnDistanceSq M 0 at floor
    rw [gram_column_distance _ pd] at floor
    simpa only [inv_inv] using (inv_anti₀ (sq_pos_of_pos (norm_pos_iff.mpr proj)) floor)

#print axioms inverse_gram_diagonal_le_projected

/-- The physical inverse Wishart diagonal has the required conditional
upper mean after freezing every other feature, with exact N-q-1 shift
when the total number of features is q+1. -/
theorem conditional_inverse_wishart_diagonal {q n : ℕ} (room : q+2<n)
    (a : Fin q→EuclideanSpace ℝ (Fin n)) (indep : LinearIndependent ℝ a) :
    let W (x : EuclideanSpace ℝ (Fin n)) := rawColumns (Fin.cons x a)
    (∫ x,((W x)ᵀ*W x)⁻¹ 0 0 ∂stdGaussian (EuclideanSpace ℝ (Fin n)))≤1/((n:ℝ)-q-2) := by
  let E := EuclideanSpace ℝ (Fin n)
  let K := Submodule.span ℝ (Set.range a)
  let W (x : E) := rawColumns (Fin.cons x a)
  have dim : finrank ℝ K=q := by simpa only [Fintype.card_fin] using finrank_span_eq_card indep
  have split := K.finrank_add_finrank_orthogonal
  have full : finrank ℝ (EuclideanSpace ℝ (Fin n))=n := by simp
  have r : 2<finrank ℝ Kᗮ := by omega
  have moment := gaussian_inverse_projected_energy Kᗮ r
  have int : Integrable (fun x : E=>(‖Kᗮ.orthogonalProjection x‖^2)⁻¹) (stdGaussian E) := by
    by_contra fail
    rw [integral_undef fail] at moment
    have positive := one_div_pos.mpr (sub_pos.mpr (show (2:ℝ)<finrank ℝ Kᗮ by exact_mod_cast r))
    linarith only [positive,moment]
  have nz : ∀ᵐ x ∂stdGaussian E,x∉K := by
    apply ae_iff.mpr
    simpa only [not_not] using gaussian_subspace_null K (by omega)
  have pos : 0 ≤ᵐ[stdGaussian E] (fun x=>((W x)ᵀ*W x)⁻¹ 0 0) := Filter.Eventually.of_forall (fun x=>
    (Matrix.posSemidef_conjTranspose_mul_self (W x)).inv.diag_nonneg)
  apply (integral_mono_of_nonneg pos int (nz.mono (fun x hx=>inverse_gram_diagonal_le_projected a x hx))).trans_eq
  rw [moment]
  have cast : (finrank ℝ Kᗮ:ℝ)=(n:ℝ)-q := by
    apply (eq_sub_iff_add_eq).mpr
    exact_mod_cast (show finrank ℝ Kᗮ+q=n by omega)
  rw [cast]

#print axioms conditional_inverse_wishart_diagonal
end VolumePaper.MultiEnd
