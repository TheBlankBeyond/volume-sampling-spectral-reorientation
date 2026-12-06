import VolumePaper.MultiEndKernelWhitening
import VolumePaper.MultiEndEstimation

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.ProjectorLimit
open scoped BigOperators

/-- The two resolvent traces of a rectangular matrix differ only by
the exact zero-eigenvalue dimension contribution. -/
theorem rectangular_ridge_trace {u v : ℕ} (M : RMat u v) {D w : ℝ} (dp : 0<D) (wp : 0<w) :
    D*(D • (1 : Square v)+w • (Mᵀ*M))⁻¹.trace+u =
      D*(D • (1 : Square u)+w • (M*Mᵀ))⁻¹.trace+v := by
  let A := D • (1 : Square v)+w • (Mᵀ*M)
  let B := D • (1 : Square u)+w • (M*Mᵀ)
  have a : A.PosDef := (Matrix.PosDef.one.smul dp).add_posSemidef
    ((posSemidef_conjTranspose_mul_self M).smul wp.le)
  have b : B.PosDef := (Matrix.PosDef.one.smul dp).add_posSemidef
    ((posSemidef_self_mul_conjTranspose M).smul wp.le)
  have ai := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp a.isUnit)
  have bi := Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det _).mp b.isUnit)
  have same : B*M=M*A := by
    simp only [A,B,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
  have inter : M*A⁻¹=B⁻¹*M := by
    calc
      M*A⁻¹=(B⁻¹*B)*M*A⁻¹ := by rw [bi,Matrix.one_mul]
      _ = B⁻¹*(M*(A*A⁻¹)) := by rw [Matrix.mul_assoc B⁻¹ B,same]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [ai,Matrix.mul_one]
  have atr := congrArg Matrix.trace ai
  have btr := congrArg Matrix.trace bi
  change (A*A⁻¹).trace=_ at atr
  change (B⁻¹*B).trace=_ at btr
  rw [show A=D • (1 : Square v)+w • (Mᵀ*M) from rfl,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.one_mul,trace_add,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,Matrix.trace_one] at atr
  rw [show B=D • (1 : Square u)+w • (M*Mᵀ) from rfl,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
    Matrix.mul_one,trace_add,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul,Matrix.trace_one] at btr
  have commute : ((Mᵀ*M)*A⁻¹).trace=(B⁻¹*(M*Mᵀ)).trace := by
    rw [Matrix.mul_assoc,inter,trace_mul_comm,Matrix.mul_assoc]
  rw [commute,Fintype.card_fin] at atr
  rw [Fintype.card_fin] at btr
  change D*A⁻¹.trace+u=D*B⁻¹.trace+v
  linarith

/-- Lower control of every ridge on a whitened kernel, with its full
trace and arbitrary positive ridge. This retains the whole raw-minor
budget when L=1 and the admissible error grows like a square root. -/
theorem restricted_ridge_whitening {u v : ℕ} (M : RMat u v) (S : Square v) (su : IsUnit S)
    {D w c : ℝ} (dp : 0<D) (wp : 0<w) (cp : 0<c)
    (strong : (S⁻¹ᵀ*S⁻¹-c • (1 : Square v)).PosSemidef) :
    (D • (1 : Square v)+(w/c) • (Mᵀ*M))⁻¹.trace≤
      (D • (1 : Square v)+w • ((M*S)ᵀ*(M*S)))⁻¹.trace := by
  have si := Matrix.isUnit_nonsing_inv_iff.mpr su
  have sd := (Matrix.isUnit_iff_isUnit_det _).mp su
  have st : IsUnit S⁻¹ᵀ := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp si)
  have sp : (S⁻¹ᵀ*S⁻¹).PosDef := (posSemidef_conjTranspose_mul_self S⁻¹).posDef_iff_isUnit.mpr (st.mul si)
  have con := inverse_difference_psd (Matrix.PosDef.one.smul cp) sp strong
  have i1 : (c • (1 : Square v))⁻¹ =c⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    simp [Matrix.smul_mul,smul_smul,cp.ne']
  have i2 : (S⁻¹ᵀ*S⁻¹)⁻¹=S*Sᵀ := by
    rw [Matrix.mul_inv_rev,←Matrix.transpose_nonsing_inv,Matrix.nonsing_inv_nonsing_inv _ sd]
  rw [i1,i2] at con
  have placed := (con.mul_mul_conjTranspose_same M).smul wp.le
  change (w • (M*(c⁻¹ • 1-S*Sᵀ)*Mᵀ)).PosSemidef at placed
  let A := D • (1 : Square u)+w • ((M*S)*(M*S)ᵀ)
  let B := D • (1 : Square u)+(w/c) • (M*Mᵀ)
  have a : A.PosDef := (Matrix.PosDef.one.smul dp).add_posSemidef
    ((posSemidef_self_mul_conjTranspose (M*S)).smul wp.le)
  have b : B.PosDef := (Matrix.PosDef.one.smul dp).add_posSemidef
    ((posSemidef_self_mul_conjTranspose M).smul (div_nonneg wp.le cp.le))
  have gap : (B-A).PosSemidef := by
    convert placed using 1
    simp only [A,B,add_sub_add_left_eq_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul,smul_sub,smul_smul,div_eq_mul_inv,transpose_mul,Matrix.mul_assoc]
  have dual := (inverse_difference_psd a b gap).trace_nonneg
  rw [trace_sub] at dual
  have one := rectangular_ridge_trace M dp (div_pos wp cp)
  have two := rectangular_ridge_trace (M*S) dp wp
  change 0≤A⁻¹.trace-B⁻¹.trace at dual
  change _=D*B⁻¹.trace+v at one
  change _=D*A⁻¹.trace+v at two
  apply le_of_mul_le_mul_left (a:=D) _ dp
  linarith only [one,two,mul_nonneg dp.le dual]

#print axioms restricted_ridge_whitening
end VolumePaper.MultiEnd
