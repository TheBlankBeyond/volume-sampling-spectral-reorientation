import VolumePaper.DesignRankOne

namespace VolumePaper.ExpansionSpectralMean
open Matrix VolumePaper.Model
noncomputable section

/-- The same signed rank-one resolvent identity applies to both barriers.
Its denominator condition is exact and permits a negative update. -/
theorem signed_resolvent {d : ℕ} (A : Square d) (hA : A.PosDef) (v : Fin d → ℝ) (t : ℝ)
    (hden : 1+t*(v ⬝ᵥ (A⁻¹ *ᵥ v)) ≠ 0) :
    (A+t • vecMulVec v v)⁻¹ = A⁻¹ -
      (t/(1+t*(v ⬝ᵥ (A⁻¹ *ᵥ v)))) • vecMulVec (A⁻¹ *ᵥ v) (A⁻¹ *ᵥ v) := by
  let w := A⁻¹ *ᵥ v
  let b := v ⬝ᵥ w
  let c := t/(1+t*b)
  let M := vecMulVec v w
  have hI : A*A⁻¹=1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hw : A *ᵥ w=v := by
    change A *ᵥ (A⁻¹ *ᵥ v)=v
    rw [mulVec_mulVec,hI,one_mulVec]
  have sym : (A⁻¹)ᵀ=A⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hA.inv.isHermitian.eq
  have hvA : v ᵥ* A⁻¹=w := by
    ext i
    unfold w vecMul mulVec dotProduct
    apply Finset.sum_congr rfl
    intro j _
    change v j * A⁻¹ j i = A⁻¹ i j * v j
    rw [show A⁻¹ j i=A⁻¹ i j from congrArg (fun D : Square d => D i j) sym,
      mul_comm]
  have hm1 : A*vecMulVec w w=M := by rw [mul_vecMulVec,hw]
  have hm2 : vecMulVec v v*A⁻¹=M := by rw [vecMulVec_mul,hvA]
  have hm3 : vecMulVec v v*vecMulVec w w=b • M := by
    rw [vecMulVec_mul_vecMulVec]
    exact vecMulVec_smul b v w
  change (A+t • vecMulVec v v)⁻¹=A⁻¹-c • vecMulVec w w
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, hI, Matrix.smul_mul,hm2,
    Matrix.mul_smul,hm1,Matrix.smul_mul,Matrix.mul_smul,hm3,smul_smul,smul_smul]
  rw [← add_smul]
  have coeff : c+t*c*b=t := by
    dsimp only [c]
    field_simp [show 1+t*b≠0 from hden]
    <;> ring
  rw [coeff, add_sub_cancel_right]

#print axioms signed_resolvent

/-- Weighted trace of the actual updated inverse. Using the identity
matrix as the weight gives the lower-barrier update. -/
theorem weighted_signed_resolvent {d : ℕ} (A P : Square d) (hA : A.PosDef)
    (v : Fin d → ℝ) (t : ℝ) (hden : 1+t*(v ⬝ᵥ (A⁻¹ *ᵥ v))≠0) :
    (P*(A+t • vecMulVec v v)⁻¹).trace = (P*A⁻¹).trace -
      (t/(1+t*(v ⬝ᵥ (A⁻¹ *ᵥ v)))) * ((A⁻¹ *ᵥ v) ⬝ᵥ (P *ᵥ (A⁻¹ *ᵥ v))) := by
  rw [signed_resolvent A hA v t hden,Matrix.mul_sub,trace_sub,Matrix.mul_smul,trace_smul,
    mul_vecMulVec,smul_eq_mul]
  congr 2
  unfold Matrix.trace dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,vecMulVec_apply,mul_comm]

#print axioms weighted_signed_resolvent

theorem resolvent_downdate_posDef {d : ℕ} (A : Square d) (hA : A.PosDef)
    (v : Fin d → ℝ) {t : ℝ} (ht : 0≤t)
    (gap : t*(v ⬝ᵥ (A⁻¹*ᵥ v))<1) :
    (A-t • vecMulVec v v).PosDef := by
  by_cases vz : v=0
  · simpa [vz] using hA
  let w := A⁻¹*ᵥ v
  let b := v ⬝ᵥ w
  have bp : 0<b := by
    simpa only [b,w,star_trivial] using hA.inv.dotProduct_mulVec_pos vz
  have hw : A*ᵥ w=v := by
    change A*ᵥ (A⁻¹*ᵥ v)=v
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),one_mulVec]
  have sym : Aᵀ=A := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hwv : w ᵥ* A=v := by
    calc
      w ᵥ* A = Aᵀ*ᵥ w := by rw [←vecMul_transpose,transpose_transpose]
      _ = _ := by rw [sym,hw]
  apply PosDef.of_dotProduct_mulVec_pos
  · exact hA.isHermitian.sub ((VolumePaper.Design.rankOne_posSemidef v).smul ht).isHermitian
  intro z hz
  simp only [star_trivial]
  let q := z ⬝ᵥ (A*ᵥ z)
  let p := v ⬝ᵥ z
  have qp : 0<q := by simpa only [q,star_trivial] using hA.dotProduct_mulVec_pos hz
  have cz : z ⬝ᵥ v=p := dotProduct_comm _ _
  have cw : w ⬝ᵥ (A*ᵥ z)=p := by rw [dotProduct_mulVec,hwv]
  have bw : w ⬝ᵥ (A*ᵥ w)=b := by rw [hw,dotProduct_comm]
  let r := p/b
  have n := hA.posSemidef.dotProduct_mulVec_nonneg (z-r • w)
  simp only [star_trivial,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,hw,cz,cw,dotProduct_comm w v] at n
  change 0≤q-r*p-r*(p-r*b) at n
  have cs : p^2≤b*q := by
    have rb : r*b=p := div_mul_cancel₀ _ bp.ne'
    have z : 0≤b*(q-r*p-r*(p-r*b)) := mul_nonneg bp.le n
    rw [rb,sub_self,mul_zero,sub_zero,mul_sub,←mul_assoc,mul_comm b r,rb] at z
    nlinarith only [z]
  rw [sub_mulVec,smul_mulVec,vecMulVec_mulVec,dotProduct_sub,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,cz]
  change 0<q-t*(p*p)
  have lower := mul_le_mul_of_nonneg_left cs ht
  change t*b<1 at gap
  have margin := mul_pos (sub_pos.mpr gap) qp
  nlinarith only [lower,margin]

#print axioms resolvent_downdate_posDef

end
end VolumePaper.ExpansionSpectralMean
