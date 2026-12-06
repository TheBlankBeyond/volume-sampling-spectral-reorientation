import VolumePaper.MultiEndOrbitPairingBound
import VolumePaper.MultiEndHaarBlockRotation
import VolumePaper.MultiEndOmissionResolvent

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators ENNReal

noncomputable def directRowResolvent {r q : ℕ} (N : ℕ) (u : ℝ) (X : RMat r q) : Square q :=
  ((N:ℝ) • (Xᵀ*X)+u • (1 : Square q))⁻¹

theorem direct_row_resolvent_measurable {r q : ℕ} (N : ℕ) (u : ℝ) :
    Measurable (directRowResolvent (r:=r) (q:=q) N u) := by
  letI : BorelSpace (RMat r q) := inferInstanceAs (BorelSpace (Fin r→Fin q→ℝ))
  let F (X : RMat r q) := (N:ℝ) • (Xᵀ*X)+u • (1 : Square q)
  have c : Continuous F := by
    apply continuous_pi; intro i; apply continuous_pi; intro j
    change Continuous (fun X : Fin r→Fin q→ℝ=>(N:ℝ)*(∑l,X l i*X l j)+u*(1 : Square q) i j)
    fun_prop
  apply measurable_pi_iff.mpr; intro i; apply measurable_pi_iff.mpr; intro j
  have adj : Continuous (fun X=>(F X).adjugate i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp c.matrix_adjugate)
  change Measurable (fun X=>(F X)⁻¹ i j)
  simp only [Matrix.inv_def,Ring.inverse_eq_inv',Matrix.smul_apply,smul_eq_mul]
  exact c.matrix_det.measurable.inv.mul adj.measurable

theorem direct_resolvent_conjugation {N r q : ℕ} (u : ℝ) (X : RMat r q) (O : RealOrthogonal q) :
    directRowResolvent N u (X*O.val)=O.valᵀ*directRowResolvent N u X*O.val := by
  let A := (N:ℝ) • (Xᵀ*X)+u • (1 : Square q)
  have oo : O.valᵀ*O.val=1 := O.property.1
  have rev : O.val*O.valᵀ=1 := O.property.2
  have eq : (N:ℝ) • ((X*O.val)ᵀ*(X*O.val))+u • (1 : Square q)=O.valᵀ*A*O.val := by
    simp only [A,transpose_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,oo,Matrix.mul_assoc]
  change _⁻¹=O.valᵀ*A⁻¹*O.val
  rw [eq,Matrix.mul_inv_rev,Matrix.mul_inv_rev,Matrix.inv_eq_right_inv rev,Matrix.inv_eq_right_inv oo]
  rw [Matrix.mul_assoc]

/-- Fixed observation pattern lower tail for the physical singular-noise
posterior. The row frame is sampled once. The rotation on its fixed block
is averaged by invariance and carries the full explicit entropy rate. -/
theorem direct_row_pairing_bound {N r s L : ℕ} (lp : 0<L)
    (e : Fin r ↪ Fin N) (f : Fin (s+L) ↪ Fin N) (w : Fin (s+L)→ℝ)
    {u c δ H : ℝ} (up : 0<u) (cp : 0<c) (dp : 0<δ) (ds : δ<1)
    (wn : ∀i,0≤w i) (wc : ∀i,w i≤c) (mass : 0<∑i,w i)
    (rank : (L:ℝ)*u⁻¹≤(δ/2)*H) (O : RealOrthogonal (s+L)) :
    let A (U : RMat N r) := directRowResolvent N u ((U.submatrix f id)ᵀ*O.val)
    ENNReal.ofReal (δ/4)*haarFrame N r e {U | H≤(A U).trace ∧
      weightedGram w (A U)≤((1-δ)*(∑i,w i)/(s+L:ℕ))*(A U).trace}≤
      ((s+L).choose L:ℝ≥0∞)*ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*∑i,w i))) := by
  let q := s+L
  let X (U : RMat N r) := (U.submatrix f id)ᵀ
  let μ := (haarFrame N r e).map X
  let A := directRowResolvent (r:=r) (q:=q) N u
  let rot (p : RMat r q×RealOrthogonal q) := p.1*p.2.val
  have mx : Measurable X := by
    apply measurable_pi_iff.mpr; intro i; apply measurable_pi_iff.mpr; intro j
    change Measurable (fun U : Fin N→Fin r→ℝ=>U (f j) i); fun_prop
  have mr : Measurable rot := by
    apply measurable_pi_iff.mpr; intro i; apply measurable_pi_iff.mpr; intro j
    change Measurable (fun p : RMat r q×RealOrthogonal q=>∑k,p.1 i k*p.2.val k j)
    refine Finset.measurable_sum univ (fun k _=>?_ )
    exact ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp measurable_fst)).mul
      ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp (measurable_subtype_coe.comp measurable_snd)))
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map mx.aemeasurable
  have fixed (g : RealOrthogonal q) : MeasurePreserving (fun x=>rot (x,g)) μ μ := haar_block_right_rotation e f g
  have bound (x : RMat r q) := inverse_positive_ridge_eigen_cap ((N:ℝ) • (xᵀ*x))
    ((posSemidef_conjTranspose_mul_self x).smul (Nat.cast_nonneg N)) up
  have ps (x) : (A x).PosSemidef := (bound x).choose
  have pair := invariant_covariance_pairing μ s L lp w A rot mr fixed (fun x g=>direct_resolvent_conjugation u x g)
    (direct_row_resolvent_measurable N u) ps (inv_pos.mpr up) cp dp ds wn wc (fun x=>(bound x).choose_spec) mass rank
  let F := {x : RMat r q | H≤(A x).trace ∧ weightedGram w (A x)≤((1-δ)*(∑i,w i)/q)*(A x).trace}
  have ma := direct_row_resolvent_measurable (r:=r) (q:=q) N u
  have ent (i j : Fin q) : Measurable (fun x=>A x i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp ma)
  have mt : Measurable (fun x=>(A x).trace) := Finset.measurable_sum univ (fun i _=>ent i i)
  have mf : MeasurableSet F := (measurableSet_le measurable_const mt).inter
    (measurableSet_le (Finset.measurable_sum univ (fun i _=>measurable_const.mul (ent i i))) (measurable_const.mul mt))
  let law : MeasurePreserving X (haarFrame N r e) μ := ⟨mx,rfl⟩
  have final := (fixed O).comp law
  change ENNReal.ofReal (δ/4)*haarFrame N r e (((fun x=>rot (x,O)) ∘ X) ⁻¹' F)≤_
  rw [final.measure_preimage mf.nullMeasurableSet]
  exact pair

#print axioms direct_row_pairing_bound
end VolumePaper.MultiEnd
