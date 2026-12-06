import VolumePaper.MultiEndDesignPad
import VolumePaper.FixedRidgeBounds

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators

/-- Attach one additional isotropic coordinate with the remaining mass.
This realizes the weighted direct sum inside the original finite-law model. -/
theorem extend_design_law {m d : ℕ} {p : Fin m → ℝ} {V : RMat m d}
    (law : Isotropic p V) {t : ℝ} (ht : 0<t) (ht1 : t<1) :
    ∃ (p' : Fin (m+1) → ℝ) (W : RMat (m+1) (d+1)), Isotropic p' W ∧
      t*basisCost V ≤ basisCost W := by
  classical
  let a := (Real.sqrt t)⁻¹
  let q := (Real.sqrt (1-t))⁻¹
  let e := @finSumFinEquiv m 1
  let f := @finSumFinEquiv d 1
  let p' (j : Fin (m+1)) := (e.symm j).elim (fun i => t*p i) (fun _ => 1-t)
  let W := designPad (a • V) q
  have st := Real.sqrt_pos.mpr ht
  have hq : 0<1-t := by linarith
  have sq := Real.sqrt_pos.mpr hq
  have at' : a*t*a=1 := by
    dsimp [a]; field_simp; nlinarith only [Real.sq_sqrt ht.le]
  have qt : q*(1-t)*q=1 := by
    dsimp [q]; field_simp; nlinarith only [Real.sq_sqrt hq.le]
  have g := law.moment
  rw [moment_gram] at g
  have small : (a • V)ᵀ*(t • diagonal p)*(a • V)=1 := by
    simp only [transpose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,g]
    rw [show a*(t*a)=1 by linarith only [at']]
    simp
  have single : (q • (1 : Square 1))ᵀ*((1-t) • (1 : Square 1))*(q • (1 : Square 1))=1 := by
    simp only [transpose_smul,transpose_one,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,smul_smul]
    rw [show q*((1-t)*q)=1 by linarith only [qt]]
    simp
  have dm : diagonal p' =
      (fromBlocks (t • diagonal p) 0 0 ((1-t) • (1 : Square 1))).submatrix e.symm e.symm := by
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    cases i <;> cases j <;> simp [p',Matrix.diagonal_apply,Matrix.one_apply,Matrix.submatrix_apply,
      Matrix.smul_apply,smul_eq_mul,apply_ite] <;> split_ifs <;> simp_all
  have law' : Isotropic p' W := by
    constructor
    · intro x
      obtain ⟨j,rfl⟩ := e.surjective x
      cases j with
      | inl j => simpa [p'] using mul_pos ht (law.positive j)
      | inr j => simpa [p'] using hq
    · rw [←e.sum_comp p',Fintype.sum_sum_type]
      simp [p',←mul_sum,law.mass]
    · rw [moment_gram]
      change ((fromBlocks (a • V) 0 0 (q • (1 : Square 1))).submatrix e.symm f.symm)ᵀ
        * diagonal p' * W = 1
      dsimp only [W,designPad]
      rw [transpose_submatrix,dm,submatrix_mul_equiv,submatrix_mul_equiv,fromBlocks_transpose,
        fromBlocks_multiply,fromBlocks_multiply]
      simp only [transpose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,small,single,fromBlocks_one]
      ext i j
      simp [f,Matrix.one_apply,Matrix.submatrix_apply]
  refine ⟨p',W,law',?_⟩
  have bound := pad_basis_cost (a • V) q (isotropic_has_basis law')
  rw [basisCost_scale V (inv_ne_zero st.ne')] at bound
  have sc : (a^2)⁻¹=t := by dsimp [a]; rw [inv_pow,inv_inv,Real.sq_sqrt ht.le]
  rwa [sc] at bound

/-- The physical isotropic design supremum is nondecreasing in rank. -/
theorem design_rank_monotone : Monotone beta := by
  apply monotone_nat_of_le_succ
  intro d
  apply csSup_le (designValues_nonempty d)
  rintro _ ⟨m,p,V,h,rfl⟩
  have pos : 0≤beta (d+1) := by
    apply Real.sSup_nonneg
    rintro _ ⟨n,p',W,_,rfl⟩
    exact VolumePaper.Ridge.basisCost_nonneg W
  by_contra! small
  have bp := lt_of_le_of_lt pos small
  have lo : beta (d+1)/basisCost V<1 := (div_lt_one bp).mpr small
  obtain ⟨t,lt',hi⟩ := exists_between lo
  have ht : 0<t := lt_of_le_of_lt (div_nonneg pos bp.le) lt'
  obtain ⟨p',W,law,floor⟩ := extend_design_law h ht hi
  have sup := le_csSup (designValues_bddAbove (d+1)) ⟨m+1,p',W,law,rfl⟩
  have high := (div_lt_iff₀ bp).mp lt'
  exact (not_le_of_gt high) (floor.trans sup)

#print axioms extend_design_law
#print axioms design_rank_monotone
end VolumePaper.MultiEnd
