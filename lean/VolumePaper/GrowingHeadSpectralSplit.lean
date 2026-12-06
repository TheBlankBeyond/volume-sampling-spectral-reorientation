import VolumePaper.FixedEndSpectralRows
import VolumePaper.GrowingHeadScoreSums

namespace VolumePaper.ExpansionSpectralMean
open Finset Matrix VolumePaper.Model VolumePaper.PairTail
noncomputable section

/-- Factoring the actual tail covariance uses exactly the ordered
positive tail eigenvalues and the original orientation. -/
theorem growing_head_spectral_split {k m : ℕ} (a : Fin (k+m) → ℝ) (ha : ∀ j,0<a j)
    (O : Square (k+m)) (hO : Orthogonal O) :
    let U : RMat (k+m) k := O.submatrix id (Fin.castAdd m)
    let Z : RMat (k+m) m := O.submatrix id (Fin.natAdd k)*diagonal (fun j => Real.sqrt (a (j.natAdd k)))
    let D : Square k := diagonal (fun j => a (j.castAdd m))
    let P : Square m := diagonal (fun j => a (j.natAdd k))
    Parseval U ∧ Zᵀ*U=0 ∧ Zᵀ*Z=P ∧ orientation a O=U*D*Uᵀ+Z*Zᵀ := by
  let U : RMat (k+m) k := O.submatrix id (Fin.castAdd m)
  let T : RMat (k+m) m := O.submatrix id (Fin.natAdd k)
  let B : Square m := diagonal (fun j => Real.sqrt (a (j.natAdd k)))
  let P : Square m := diagonal (fun j => a (j.natAdd k))
  let D : Square k := diagonal (fun j => a (j.castAdd m))
  have gram (i j : Fin (k+m)) : (Oᵀ*O) i j=(1 : Square (k+m)) i j :=
    congrArg (fun x : Square (k+m) => x i j) hO
  have u : Parseval U := by
    ext x y
    have e : (Uᵀ*U) x y=(Oᵀ*O) (x.castAdd m) (y.castAdd m) := rfl
    rw [e,gram]
    simp [Matrix.one_apply,Fin.ext_iff]
  have t : Tᵀ*T=1 := by
    ext x y
    have e : (Tᵀ*T) x y=(Oᵀ*O) (x.natAdd k) (y.natAdd k) := rfl
    rw [e,gram]
    simp [Matrix.one_apply,Fin.ext_iff]
  have orth : Tᵀ*U=0 := by
    ext x y
    have e : (Tᵀ*U) x y=(Oᵀ*O) (x.natAdd k) (y.castAdd m) := rfl
    rw [e,gram]
    have ne : x.natAdd k≠y.castAdd m := by
      intro eq
      have h := congrArg Fin.val eq
      change k+x.val=y.val at h
      have := y.isLt
      omega
    simp [Matrix.one_apply,ne]
  have BB : B*B=P := by
    change diagonal _ * diagonal _=diagonal _
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun j => Real.mul_self_sqrt (ha _).le)
  have Bs : Bᵀ=B := diagonal_transpose _
  refine ⟨u, ?_, ?_, ?_⟩
  · change (T*B)ᵀ*U=0
    rw [transpose_mul,Matrix.mul_assoc,orth,Matrix.mul_zero]
  · change (T*B)ᵀ*(T*B)=P
    rw [transpose_mul,Bs,←Matrix.mul_assoc,Matrix.mul_assoc B, t,Matrix.mul_one,BB]
  · change orientation a O=U*D*Uᵀ+(T*B)*(T*B)ᵀ
    have q : (T*B)*(T*B)ᵀ=T*P*Tᵀ := by
      rw [transpose_mul,Bs,Matrix.mul_assoc T B,←Matrix.mul_assoc B B,BB,←Matrix.mul_assoc T]
    rw [q]
    ext i j
    rw [pairtail_orient_entry,Fin.sum_univ_add]
    rw [Matrix.add_apply,Matrix.mul_apply,Matrix.mul_apply]
    simp only [D,P,Matrix.mul_diagonal,Matrix.transpose_apply,U,T,Matrix.submatrix_apply,id_eq]

#print axioms growing_head_spectral_split

end
end VolumePaper.ExpansionSpectralMean
