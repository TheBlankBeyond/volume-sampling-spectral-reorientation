import VolumePaper.MultiEndCorrelatedNoiseEstimator

namespace VolumePaper.MultiEnd
open Matrix Finset Real Filter VolumePaper.Model
open scoped BigOperators Topology

/-- The actual correlated noise may be singular, as happens after revealing
all repetitions. Regularize the estimator's finite loss and take its
ordinary scalar limit; no generalized inverse or rank continuity is used. -/
theorem correlated_direct_estimator {q r v : ℕ} (R : RMat q r)
    (V : RMat r v) (pv : Parseval V) (O : Square q) (ort : Orthogonal O)
    (C : RMat v q) (w : Fin q→ℝ) (wn : ∀i,0≤w i) {L u : ℝ}
    (lp : 0<L) (up : 0<u) (cap : ∀i,L⁻¹*w i≤u/2) :
    let B := Rᵀ*O
    let G := O*diagonal w*Oᵀ
    let P := (1 : Square v)-C*(R*V)
    (∑i,w i*(Bᵀ*B+u • (1 : Square q))⁻¹ i i)+((v:ℝ)-q)*L ≤
      (L • (P*Pᵀ)+C*G*Cᵀ).trace := by
  let B := Rᵀ*O
  let Q := Bᵀ*B+u • (1 : Square q)
  let G := O*diagonal w*Oᵀ
  let P := (1 : Square v)-C*(R*V)
  let F := (L • (P*Pᵀ)+C*G*Cᵀ).trace
  let H := (∑i,w i*Q⁻¹ i i)+((v:ℝ)-q)*L
  have pp : Q.PosDef := by
    dsimp only [Q]; rw [add_comm]
    exact (Matrix.PosDef.one.smul up).add_posSemidef (posSemidef_conjTranspose_mul_self B)
  have near : Tendsto (fun ε : ℝ=>ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have right : Tendsto (fun ε : ℝ=>F+ε*(C*Cᵀ).trace) (𝓝[>] 0) (𝓝 F) := by
    simpa using (tendsto_const_nhds (x:=F)).add (near.mul_const (C*Cᵀ).trace)
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=H)) right
  have pert : 0<(u/2)*L := mul_pos (by positivity) lp
  filter_upwards [self_mem_nhdsWithin,near.eventually_lt_const pert] with ε ep bound
  change 0<ε at ep
  have ec : L⁻¹*ε≤u/2 := by
    rw [←div_eq_inv_mul]; exact (div_le_iff₀ lp).mpr bound.le
  have pay := correlated_direct_estimator_positive R V pv O ort C (fun i=>w i+ε)
    (fun i=>add_pos_of_nonneg_of_pos (wn i) ep) lp up (fun i=>by rw [mul_add]; linarith only [cap i,ec])
  have bigger := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right ep.le : w i≤w i+ε) (pp.inv.diag_pos (i:=i)).le)
  have add : diagonal (fun i=>w i+ε)=diagonal w+ε • (1 : Square q) := by
    ext i j; by_cases eq : i=j <;> simp [eq,diagonal_apply,Matrix.one_apply]
  have oo : O*Oᵀ=1 := mul_eq_one_comm.mp ort
  dsimp only at pay
  rw [add,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,oo,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,←add_assoc,
    trace_add,trace_smul,smul_eq_mul] at pay
  exact (add_le_add bigger le_rfl).trans pay

#print axioms correlated_direct_estimator
end VolumePaper.MultiEnd
