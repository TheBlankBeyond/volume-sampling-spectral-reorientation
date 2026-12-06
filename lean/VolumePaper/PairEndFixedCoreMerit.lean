import VolumePaper.PairEndDirectSymmetric

namespace VolumePaper.PairEnd
open Matrix VolumePaper.Model
open scoped MatrixOrder
noncomputable section

def fixedCoreMerit {d : ℕ} (H Q : Square d) (a : ℝ) : ℝ :=
    Q.trace-((H+Q)⁻¹*(Q*Q+a • Q)).trace

theorem fixed_core_merit_identity {d : ℕ} (H Q : Square d) (a : ℝ)
    (positive : (H+Q).PosDef) :
    fixedCoreMerit H Q a=(H-a • 1).trace-((H+Q)⁻¹*(H*H-a • H)).trace := by
  let L := H+Q
  have inv : L⁻¹*L=1 := Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det L).mp positive.isUnit)
  have inv' : L*L⁻¹=1 := mul_eq_one_comm.mp inv
  have e : Q*Q+a • Q=L*L-L*H-H*L+a • L+(H*H-a • H) := by
    dsimp [L]
    simp only [smul_add]
    noncomm_ring
  have cyc : (L⁻¹*(H*L)).trace=H.trace := by
    rw [trace_mul_comm,Matrix.mul_assoc,inv',Matrix.mul_one]
  have tr : (L⁻¹*(Q*Q+a • Q)).trace=
      L.trace-H.trace-H.trace+(a • (1:Square d)).trace+(L⁻¹*(H*H-a • H)).trace := by
    rw [e,Matrix.mul_add,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_smul,
      ←Matrix.mul_assoc L⁻¹ L,inv,Matrix.one_mul,←Matrix.mul_assoc L⁻¹ L,inv,Matrix.one_mul,
      trace_add,trace_add,trace_sub,trace_sub,cyc]
  unfold fixedCoreMerit
  change Q.trace-(L⁻¹*(Q*Q+a • Q)).trace=(H-a • 1).trace-(L⁻¹*(H*H-a • H)).trace
  rw [tr,trace_sub,show L.trace=H.trace+Q.trace from trace_add _ _]
  ring

/-- The finite grouped certificate may lower the heads and the
interpolation covariance, while raising the cap on the tail. -/
theorem fixed_core_merit_lower {d : ℕ} (H H' Q Q' : Square d) (A a : ℝ)
    (hp : H.PosDef) (hp' : H'.PosDef) (qp : Q.PosSemidef) (qp' : Q'.PosSemidef)
    (heads : (H-H').PosSemidef) (cov : (Q-Q').PosSemidef)
    (a0 : 0≤a) (cap : A≤a) (cross : (H'*H'-a • H').PosSemidef) :
    fixedCoreMerit H' Q' a≤fixedCoreMerit H Q A := by
  apply le_trans (b:=fixedCoreMerit H' Q a)
  · rw [fixed_core_merit_identity _ _ _ (hp'.add_posSemidef qp'),
      fixed_core_merit_identity _ _ _ (hp'.add_posSemidef qp)]
    have e : H'+Q-(H'+Q')=Q-Q' := by abel
    have diff := covariance_inverse_antitone (H'+Q') (H'+Q) (hp'.add_posSemidef qp')
      (hp'.add_posSemidef qp) (e ▸ cov)
    have cmp := nonneg_product_trace _ _ diff cross
    rw [Matrix.sub_mul,trace_sub] at cmp
    linarith only [cmp]
  apply le_trans (b:=fixedCoreMerit H Q a)
  · have e : H+Q-(H'+Q)=H-H' := by abel
    have diff := covariance_inverse_antitone (H'+Q) (H+Q) (hp'.add_posSemidef qp)
      (hp.add_posSemidef qp) (e ▸ heads)
    have qps : (Q*Q).PosSemidef := by
      simpa only [qp.isHermitian.eq] using Matrix.posSemidef_conjTranspose_mul_self Q
    have cmp := nonneg_product_trace _ _ diff (qps.add (qp.smul a0))
    rw [Matrix.sub_mul,trace_sub] at cmp
    unfold fixedCoreMerit
    linarith only [cmp]
  · unfold fixedCoreMerit
    have P := (hp.add_posSemidef qp).inv.posSemidef
    have cmp := nonneg_product_trace _ _ P (qp.smul (sub_nonneg.mpr cap))
    rw [sub_smul,Matrix.mul_sub,trace_sub] at cmp
    rw [Matrix.mul_add,trace_add,Matrix.mul_add,trace_add]
    linarith only [cmp]

theorem fixed_core_coord_box (X : Square 2) (v t T : Fin 2→ℝ) (A A0 a : ℝ)
    (A00 : 0≤A0) (AA : A0≤A) (Aa : A≤a) (t0 : ∀i,0≤t i) (tT : ∀i,t i≤T i)
    (H h : Fin 2→ℝ) (hp : ∀i,0<h i) (hH : ∀i,h i≤H i) (headCap : ∀i,a≤h i) :
    let Q := X⁻¹*(A • vecMulVec v v+diagonal T)*X⁻¹ᵀ
    let Q' := X⁻¹*(A0 • vecMulVec v v+diagonal t)*X⁻¹ᵀ
    fixedCoreMerit (diagonal h) Q' a≤fixedCoreMerit (diagonal H) Q A := by
  let Q := X⁻¹*(A • vecMulVec v v+diagonal T)*X⁻¹ᵀ
  let Q' := X⁻¹*(A0 • vecMulVec v v+diagonal t)*X⁻¹ᵀ
  have vpsd : (vecMulVec v v).PosSemidef := by
    let x : Matrix (Fin 2) (Fin 1) ℝ := fun i _ => v i
    have eq : x*xᴴ=vecMulVec v v := by
      ext i j
      simp [x,Matrix.mul_apply,vecMulVec_apply]
    rw [←eq]
    exact posSemidef_self_mul_conjTranspose x
  have ps (p : ℝ) (pp : 0≤p) (w : Fin 2→ℝ) (wp : ∀i,0≤w i) :
      (X⁻¹*(p • vecMulVec v v+diagonal w)*X⁻¹ᵀ).PosSemidef :=
    ((vpsd.smul pp).add (posSemidef_diagonal_iff.mpr wp)).mul_mul_conjTranspose_same X⁻¹
  have head (i : Fin 2) : 0<H i := (hp i).trans_le (hH i)
  have cross : (diagonal h*diagonal h-a • diagonal h).PosSemidef := by
    rw [Matrix.diagonal_mul_diagonal,←diagonal_smul,diagonal_sub]
    exact posSemidef_diagonal_iff.mpr (fun i => by
      change 0≤h i*h i-a*h i
      nlinarith only [mul_nonneg (hp i).le (sub_nonneg.mpr (headCap i))])
  have ord : (diagonal H-diagonal h).PosSemidef := by
    rw [diagonal_sub]
    exact posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (hH i))
  have diff : (Q-Q').PosSemidef := by
    dsimp [Q,Q']
    rw [←Matrix.sub_mul,←Matrix.mul_sub,add_sub_add_comm,←sub_smul,diagonal_sub]
    exact ps _ (sub_nonneg.mpr AA) _ (fun i => sub_nonneg.mpr (tT i))
  exact fixed_core_merit_lower _ _ Q Q' A a (posDef_diagonal_iff.mpr head)
    (posDef_diagonal_iff.mpr hp) (ps A (A00.trans AA) T (fun i => (t0 i).trans (tT i)))
    (ps A0 A00 t t0) ord diff (A00.trans (AA.trans Aa)) Aa cross

#print axioms fixed_core_merit_lower
#print axioms fixed_core_coord_box
end
end VolumePaper.PairEnd
