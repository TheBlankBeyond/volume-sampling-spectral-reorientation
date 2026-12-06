import VolumePaper.MultiEndRidge

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Squared distance from column i to the span of all other columns.
Fixing the i-th coefficient to one allows precisely all signed linear
combinations of the other columns in the residual. -/
noncomputable def columnDistanceSq {u v : ℕ} (M : RMat u v) (i : Fin v) : ℝ :=
  sInf {a | ∃ z : Fin v → ℝ,z i=1 ∧ a=(M*ᵥz) ⬝ᵥ (M*ᵥz)}

/-- The reciprocal-distance formula used by the Gaussian deletion test,
with the actual least-squares minimum attained. -/
theorem gram_column_distance {u v : ℕ} (M : RMat u v) (h : (Mᵀ*M).PosDef) (i : Fin v) :
    columnDistanceSq M i = ((Mᵀ*M)⁻¹ i i)⁻¹ := by
  classical
  let P := Mᵀ*M
  let d := (P⁻¹ i i)⁻¹
  let w := P⁻¹*ᵥ(Pi.single i d)
  have hu := (Matrix.isUnit_iff_isUnit_det P).mp h.isUnit
  have hw : w i=1 := by
    change P⁻¹ i ⬝ᵥ Pi.single i d=1
    rw [dotProduct_single]
    exact mul_inv_cancel₀ h.inv.diag_pos.ne'
  have Pw : P*ᵥw=Pi.single i d := by
    dsimp only [w]
    rw [mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec]
  have energy (z : Fin v → ℝ) : (M*ᵥz) ⬝ᵥ (M*ᵥz)= z ⬝ᵥ (P*ᵥz) := by
    rw [show P=Mᵀ*M from rfl,←mulVec_mulVec,dotProduct_mulVec z Mᵀ,vecMul_transpose]
  have diag : w ⬝ᵥ (P*ᵥw)=d := by rw [Pw,dotProduct_single,hw,one_mul]
  have symm : Pᵀ=P := h.isHermitian
  apply IsLeast.csInf_eq
  refine ⟨⟨w,hw,diag.symm.trans (energy w).symm⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have cross : z ⬝ᵥ (P*ᵥw)=d := by rw [Pw,dotProduct_single,hz,one_mul]
  have other : w ⬝ᵥ (P*ᵥz)=d := by
    rw [←dotProduct_transpose_mulVec P z w,symm,cross]
  have diff := h.posSemidef.dotProduct_mulVec_nonneg (z-w)
  change 0≤(z-w) ⬝ᵥ (P*ᵥ(z-w)) at diff
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,cross,other,diag] at diff
  rw [energy]
  linarith

theorem gram_trace_reciprocal_distances {u v : ℕ} (M : RMat u v) (h : (Mᵀ*M).PosDef) :
    (Mᵀ*M)⁻¹.trace=∑i,(columnDistanceSq M i)⁻¹ := by
  simp only [gram_column_distance M h,inv_inv,Matrix.trace,Matrix.diag]

/-- Counting the columns below a squared-distance cap gives the simultaneous
unregularized inverse-trace floor on each tested tall Gram. -/
theorem gram_trace_of_distance_count {u v j : ℕ} (M : RMat u v) (h : (Mᵀ*M).PosDef)
    (T : ℝ) (hT : 0<T)
    (few : ((univ : Finset (Fin v)).filter (fun i => T<columnDistanceSq M i)).card≤j) :
    (v-j:ℕ)/T≤(Mᵀ*M)⁻¹.trace := by
  classical
  let S := (univ : Finset (Fin v)).filter (fun i => columnDistanceSq M i≤T)
  have c : (v-j:ℕ)≤S.card := by
    have all := card_filter_add_card_filter_not (s:=(univ : Finset (Fin v)))
      (p:=fun i => columnDistanceSq M i≤T)
    simp only [not_le,card_univ,Fintype.card_fin] at all
    dsimp [S]
    omega
  have pos (i : Fin v) : 0<columnDistanceSq M i := by
    rw [gram_column_distance M h]
    exact inv_pos.mpr h.inv.diag_pos
  rw [gram_trace_reciprocal_distances M h]
  calc
    _ ≤ (S.card:ℝ)*T⁻¹ := by rw [div_eq_mul_inv]; gcongr
    _ = ∑ _ ∈ S,T⁻¹ := by simp
    _ ≤ ∑ i ∈ S,(columnDistanceSq M i)⁻¹ := sum_le_sum (fun i hi =>
      (inv_le_inv₀ hT (pos i)).mpr (mem_filter.mp hi).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => (inv_pos.mpr (pos i)).le)

#print axioms gram_column_distance
#print axioms gram_trace_of_distance_count
end VolumePaper.MultiEnd
