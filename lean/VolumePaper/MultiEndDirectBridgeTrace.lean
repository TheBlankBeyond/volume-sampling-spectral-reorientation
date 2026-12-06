import VolumePaper.MultiEndHaarWeightedOmissions

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

theorem eigenvalues_le_of_scalar_cap {n : ℕ} (A : Square n) (ps : A.PosSemidef) (a : ℝ)
    (cap : (a • (1 : Square n)-A).PosSemidef) : ∀i,ps.isHermitian.eigenvalues i≤a := by
  let O : RealOrthogonal n := ps.isHermitian.eigenvectorUnitary
  let v := ps.isHermitian.eigenvalues
  have rep : A=O.val*diagonal v*O.valᵀ := by simpa [O,v] using ps.isHermitian.spectral_theorem
  have back : O.valᵀ*O.val=1 := O.property.1
  have con : (O.valᵀ*(a • (1 : Square n)-A)*O.val).PosSemidef := cap.conjTranspose_mul_mul_same O.val
  have eq : O.valᵀ*(a • (1 : Square n)-A)*O.val=a • 1-diagonal v := by
    rw [rep,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,back]
    simp only [Matrix.mul_assoc,back,Matrix.mul_one,←Matrix.mul_assoc,back,Matrix.one_mul]
    rw [Matrix.mul_assoc,back,Matrix.mul_one]
  rw [eq] at con
  intro i
  simpa only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one,
    diagonal_apply_eq,sub_nonneg] using con.diag_nonneg (i:=i)

/-- Compress the inverse row Gram into the complementary bridge axes.
The trace correction is exact and the largest eigenvalue is bounded
uniformly over the tested row pattern. -/
theorem direct_bridge_trace {N q r b : ℕ} (np : 0<N) (R : RMat q r) (C : RMat q b)
    (comp : R*Rᵀ+C*Cᵀ=1) (con : ((1 : Square b)-Cᵀ*C).PosSemidef)
    {u : ℝ} (up : 0<u) :
    let A := ((N:ℝ) • (R*Rᵀ)+u • (1 : Square q))⁻¹
    let B := Cᵀ*A*C
    (∃h : B.PosSemidef,∀i,h.isHermitian.eigenvalues i≤u⁻¹) ∧
      B.trace=(1+u/N)*A.trace-(q:ℝ)/N := by
  let F := (N:ℝ) • (R*Rᵀ)+u • (1 : Square q)
  let A := F⁻¹
  let B := Cᵀ*A*C
  have pp := ((posSemidef_self_mul_conjTranspose R).smul (Nat.cast_nonneg N : 0≤(N:ℝ)))
  have fp : F.PosDef := by
    dsimp only [F]; rw [add_comm]; exact (Matrix.PosDef.one.smul up).add_posSemidef pp
  have bp : B.PosSemidef := fp.inv.posSemidef.conjTranspose_mul_mul_same C
  have gap : (F-u • (1 : Square q)).PosSemidef := by simpa [F] using pp
  have aCap := inverse_difference_psd (Matrix.PosDef.one.smul up) fp gap
  have one : (u • (1 : Square q))⁻¹=u⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    simp [Matrix.smul_mul,smul_smul,up.ne']
  rw [one] at aCap
  have aComp : (Cᵀ*(u⁻¹ • (1 : Square q)-A)*C).PosSemidef := aCap.conjTranspose_mul_mul_same C
  have bc : (u⁻¹ • (1 : Square b)-B).PosSemidef := by
    have g := (con.smul (inv_pos.mpr up).le).add aComp
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,smul_sub] at g
    convert g using 1; dsimp only [B]; abel
  refine ⟨⟨bp,eigenvalues_le_of_scalar_cap B bp _ bc⟩,?_⟩
  have ru : R*Rᵀ=1-C*Cᵀ := eq_sub_of_add_eq comp
  have inv : F*A=1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp fp.isUnit)
  have h := congrArg Matrix.trace inv
  change (((N:ℝ) • (R*Rᵀ)+u • (1 : Square q))*A).trace=(1 : Square q).trace at h
  rw [ru,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.sub_mul,Matrix.one_mul,
    trace_add,trace_smul,trace_smul,trace_sub,trace_one,Fintype.card_fin] at h
  have cyc : (C*Cᵀ*A).trace=B.trace := by
    change (C*Cᵀ*A).trace=(Cᵀ*A*C).trace
    exact (Matrix.trace_mul_cycle _ _ _).symm
  rw [cyc] at h
  change B.trace=_
  have nr : 0<(N:ℝ) := by exact_mod_cast np
  field_simp
  change (N:ℝ)*(A.trace-B.trace)+u*A.trace=q at h
  linarith only [h]

#print axioms direct_bridge_trace
end VolumePaper.MultiEnd
