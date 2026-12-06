import VolumePaper.UniversalEqualization
import VolumePaper.PairTailSpectralData
import Mathlib.Tactic.LinearCombination

namespace VolumePaper.FixedEnd.PairLocal
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

private noncomputable def mixFactor : ℝ := (Real.sqrt 2)⁻¹

private theorem factor_sq : mixFactor^2=1/2 := by
  norm_num [mixFactor,inv_pow,Real.sq_sqrt]

private def doubledAxis (h : ℕ) :
    Fin (h+1+h+1)≃(Fin (h+1) ⊕ Fin (h+1)) where
  toFun := Fin.cases (.inl 0) (fun j => (finSumFinEquiv.symm j).elim
    Sum.inr (fun t : Fin h => Sum.inl t.succ))
  invFun := Sum.elim (Fin.cases 0 (fun j : Fin h => (Fin.natAdd (h+1) j).succ))
    (fun i : Fin (h+1) => (Fin.castAdd h i).succ)
  left_inv := Fin.cases rfl (fun j => by
    obtain ⟨k,rfl⟩ := finSumFinEquiv.surjective j
    cases k <;> simp)
  right_inv := by
    rintro (k|i)
    · refine Fin.cases ?_ (fun j => ?_) k
      · rfl
      · simp [finSumFinEquiv_symm_apply_natAdd]
    · simp [finSumFinEquiv_symm_apply_castAdd]

private noncomputable def paired {m : ℕ} (H A : Square m) :
    Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  fromBlocks (mixFactor • H) (mixFactor • A) (mixFactor • H) ((-mixFactor) • A)

private theorem paired_orthogonal {m : ℕ} (H A : Square m) (hH : Orthogonal H) (hA : Orthogonal A) :
    (paired H A)ᵀ*(paired H A)=1 := by
  have hh : Hᵀ*H=1 := hH
  have aa : Aᵀ*A=1 := hA
  rw [paired,fromBlocks_transpose,fromBlocks_multiply]
  simp only [transpose_neg,Matrix.neg_mul,Matrix.mul_neg,smul_neg,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,neg_mul,mul_neg,
    neg_neg,hh,aa,←sq,factor_sq,neg_smul,add_neg_cancel,neg_add_cancel]
  rw [←add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul,fromBlocks_one]

/-- In a doubled group, the symmetric subspace keeps its supplied basis
and the antisymmetric subspace accepts any independent orthogonal basis. -/
theorem doubled_flat_group (h : ℕ) (H A : Square (h+1)) (hH : Orthogonal H) (hA : Orthogonal A)
    (HC : ∀ i,H i 0=1/Real.sqrt (h+1:ℕ)) (u : Fin (h+1+h)→ℝ) :
    ∃ Q : Square (h+1+h+1),Orthogonal Q ∧ (∀ i,Q i 0=1/Real.sqrt (h+1+h+1:ℕ)) ∧
      ∀ i,∃ j : Fin (h+1),((h+1+h+1:ℕ):ℝ)*(∑ k,u k*(Q i k.succ)^2)=
        ((h+1:ℕ):ℝ)*((∑ k : Fin (h+1),u (k.castAdd h)*(A j k)^2)+
          ∑ k : Fin h,u (Fin.natAdd (h+1) k)*(H j k.succ)^2) := by
  let e := doubledAxis h
  let Q := (paired H A).submatrix e e
  have orth : Orthogonal Q := by
    change Qᵀ*Q=1
    rw [show Q=(paired H A).submatrix e e from rfl,transpose_submatrix,submatrix_mul_equiv,
      paired_orthogonal H A hH hA,submatrix_one_equiv]
  have e0 : e 0=.inl 0 := rfl
  have big (k : Fin (h+1)) : e (k.castAdd h).succ=.inr k := by
    simp [e,doubledAxis,finSumFinEquiv_symm_apply_castAdd]
  have small (k : Fin h) : e (Fin.natAdd (h+1) k).succ=.inl k.succ := by
    simp [e,doubledAxis,finSumFinEquiv_symm_apply_natAdd]
  have scale : ((h+1+h+1:ℕ):ℝ)*mixFactor^2=((h+1:ℕ):ℝ) := by rw [factor_sq]; push_cast; ring
  have root : mixFactor*(1/Real.sqrt (h+1:ℕ))=1/Real.sqrt (h+1+h+1:ℕ) := by
    rw [show ((h+1+h+1:ℕ):ℝ)=2*((h+1:ℕ):ℝ) by push_cast; ring,Real.sqrt_mul (by norm_num)]
    simp [mixFactor,mul_comm]
  refine ⟨Q,orth,?_,?_⟩
  · intro i
    change paired H A (e i) (e 0)=_
    rw [e0]
    cases e i <;> simp only [paired,fromBlocks_apply₁₁,fromBlocks_apply₂₁,Matrix.smul_apply,smul_eq_mul,HC,root]
  · intro i
    cases ij : e i with
    | inl j =>
      refine ⟨j,?_⟩
      rw [Fin.sum_univ_add]
      simp only [Q,submatrix_apply,ij,big,small,paired,fromBlocks_apply₁₂,fromBlocks_apply₁₁,
        Matrix.smul_apply,smul_eq_mul,mul_pow]
      simp_rw [show ∀ a x : ℝ,a*(mixFactor^2*x)=mixFactor^2*(a*x) by intros; ring,
        ←mul_sum,←mul_add,←mul_assoc,scale]
    | inr j =>
      refine ⟨j,?_⟩
      rw [Fin.sum_univ_add]
      simp only [Q,submatrix_apply,ij,big,small,paired,fromBlocks_apply₂₂,fromBlocks_apply₂₁,
        Matrix.smul_apply,smul_eq_mul,mul_pow,neg_sq]
      simp_rw [show ∀ a x : ℝ,a*(mixFactor^2*x)=mixFactor^2*(a*x) by intros; ring,
        ←mul_sum,←mul_add,←mul_assoc,scale]

end VolumePaper.FixedEnd.PairLocal

