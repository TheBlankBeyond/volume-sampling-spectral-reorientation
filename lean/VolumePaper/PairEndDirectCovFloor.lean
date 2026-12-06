import VolumePaper.PairEndDirectGroupedTrace
import VolumePaper.PairEndDirectSupport
import VolumePaper.UniversalHarmonic

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- A uniform floor on the contrast loads remains a uniform eigenvalue
floor after the actual cross-group interpolation change of basis. -/
theorem group_covariance_floor {r : ℕ} (X : Square r) (w t : Fin r → ℝ) (A g : ℝ)
    (ap : 0≤A) (gp : 0≤g) (low : ∀i,g≤t i) (unit : X.det≠0)
    (gram : X*Xᵀ=1-vecMulVec w w) :
    (X⁻¹*(A • vecMulVec w w+diagonal t)*X⁻¹ᵀ-g • 1).PosSemidef := by
  let P := vecMulVec w w
  let G := A • P + diagonal t
  have ppos : P.PosSemidef := by
    simpa using (Matrix.posSemidef_vecMulVec_self_star w)
  have dpos : (diagonal (fun j => t j-g)).PosSemidef := posSemidef_diagonal_iff.mpr
    (fun j => sub_nonneg.mpr (low j))
  have deq : diagonal (fun j => t j-g)=diagonal t-g • (1 : Square r) := by
    ext i j
    by_cases h : i=j <;> simp [diagonal_apply,Matrix.one_apply,h]
  have Gpos : (G-g • (X*Xᵀ)).PosSemidef := by
    rw [gram]
    change (A • P+diagonal t-g • (1-P)).PosSemidef
    convert (ppos.smul (add_nonneg ap gp)).add dpos using 1
    rw [deq,add_smul,smul_sub]
    abel
  have H := Gpos.mul_mul_conjTranspose_same X⁻¹
  change (X⁻¹*(G-g • (X*Xᵀ))*X⁻¹ᵀ).PosSemidef at H
  have left : X⁻¹*X=1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr unit)
  have right : Xᵀ*X⁻¹ᵀ=1 := by rw [←transpose_mul,left,transpose_one]
  simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    ←Matrix.mul_assoc X⁻¹ X,left,Matrix.one_mul,right] using H

/-- The extremal squared trace for any fixed trace and spectral floor.
This is used for two heads and three heads with their original constants. -/
theorem trace_square_from_floor {r : ℕ} (Q : Square r) (g : ℝ) (floor : (Q-g • 1).PosSemidef) :
    (Q*Q).trace≤(Q.trace-((r:ℝ)-1)*g)^2+((r:ℝ)-1)*g^2 := by
  let Z := Q-g • 1
  let H := floor.isHermitian
  let V := (H.eigenvectorUnitary : Square r)
  let d := H.eigenvalues
  have orth : Vᵀ*V=1 := Unitary.coe_star_mul_self H.eigenvectorUnitary
  have spectrum : Z=orientation d V := H.spectral_theorem
  have zz : Z*Z=orientation (fun j => d j*d j) V := by
    rw [spectrum]
    unfold orientation
    simp only [Matrix.mul_assoc,←Matrix.mul_assoc Vᵀ V,orth,Matrix.one_mul,
      ←Matrix.mul_assoc (diagonal d) (diagonal d),diagonal_mul_diagonal]
  have mass : Z.trace=∑j,d j := by rw [spectrum,universal_trace_orientation d V orth]
  have cap (i) : d i≤∑j,d j := single_le_sum (s:=univ) (fun j _ => floor.eigenvalues_nonneg j) (mem_univ i)
  have cmp := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (cap i) (floor.eigenvalues_nonneg i))
  have var : (Z*Z).trace≤Z.trace^2 := by
    rw [zz,universal_trace_orientation _ V orth,mass,pow_two]
    simpa only [←sum_mul] using cmp
  have tr : Z.trace=Q.trace-g*r := by simp [Z,trace_sub,trace_smul,smul_eq_mul]
  have qeq : Q=Z+g • 1 := by dsimp [Z]; abel
  have exp : (Q*Q).trace=(Z*Z).trace+2*g*Z.trace+g^2*r := by
    conv_lhs => rw [qeq,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add]
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,trace_add,trace_smul,
      trace_one,smul_eq_mul,Fintype.card_fin]
    ring
  rw [exp,tr]
  rw [tr] at var
  nlinarith only [var]

end
end VolumePaper.PairEnd
