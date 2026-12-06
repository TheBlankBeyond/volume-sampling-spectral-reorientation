import VolumePaper.CSSZeroTail
import VolumePaper.CSSProjectionLoss
import VolumePaper.PairTailTheorem

namespace VolumePaper.CSSEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- Refined CSS projection bound in the spectral coordinates of the
actual real data Gram. The data matrix can be rectangular or singular. -/
theorem css_projection_oriented {m d q : ℕ} (hq : 0<q)
    (X : RMat m (d+2+q)) (v : Fin (d+2+q) → ℝ) (hv : ∀ i,0≤v i)
    (hvOrder : Antitone v) (O : Square (d+2+q)) (hO : Orthogonal O)
    (hG : Xᵀ*X=orientation v O) :
    ∃ I : Finset (Fin (d+2+q)), I.card=d+2 ∧
      let S := ∑ j : Fin q, v (j.natAdd (d+2))
      let A := v ((⟨0,hq⟩:Fin q).natAdd (d+2))
      projectionLoss X I ≤ ((d:ℝ)+3)*S-2/3*(S-A) := by
  classical
  let k := d+2
  let W := O.submatrix id (Fin.castAdd q)
  let U := O.submatrix id (Fin.natAdd k)
  let w (j : Fin q) := v (j.natAdd k)
  let V := diagonal (fun j => Real.sqrt (w j))
  let Z := U*V
  let A := w ⟨0,hq⟩
  have vals (i j : Fin (k+q)) :
      (∑ a,O a i*O a j)=if i=j then 1 else 0 := by
    have h := congrArg (fun M : Square (k+q) => M i j) hO
    simpa [Matrix.mul_apply,Matrix.one_apply] using h
  have hW : Parseval W := by
    ext i j
    simpa [W,Matrix.mul_apply,Matrix.one_apply,Fin.castAdd_inj] using vals (i.castAdd q) (j.castAdd q)
  have hU : Parseval U := by
    ext i j
    simpa [U,Matrix.mul_apply,Matrix.one_apply,Fin.natAdd_inj] using vals (i.natAdd k) (j.natAdd k)
  have hWU : Wᵀ*U=0 := by
    ext i j
    have ne : i.castAdd q≠j.natAdd k := by
      intro h
      have H := congrArg Fin.val h
      change i.val=k+j.val at H
      have := i.isLt
      omega
    simpa [W,U,Matrix.mul_apply,ne] using vals (i.castAdd q) (j.natAdd k)
  have hWZ : Wᵀ*Z=0 := by rw [show Z=U*V from rfl,←Matrix.mul_assoc,hWU,Matrix.zero_mul]
  have hV : Vᵀ=V := by
    ext i j
    by_cases he : i=j
    · subst j
      rfl
    · simp [V,transpose_apply,diagonal_apply,he,Ne.symm he]
  have vv : V*V=diagonal w := by
    rw [show V=diagonal (fun j => Real.sqrt (w j)) from rfl,diagonal_mul_diagonal]
    congr 1
    funext j
    exact Real.mul_self_sqrt (hv _)
  have gz : Zᵀ*Z=diagonal w := by
    rw [show Z=U*V from rfl,transpose_mul,hV,Matrix.mul_assoc,
      ←Matrix.mul_assoc Uᵀ U V,show Uᵀ*U=1 from hU, Matrix.one_mul,vv]
  have zt : Z*Zᵀ=U*diagonal w*Uᵀ := by
    rw [show Z=U*V from rfl,transpose_mul,hV]
    rw [show U*V*(V*Uᵀ)=U*(V*V)*Uᵀ by simp only [Matrix.mul_assoc],vv]
  have tailCap (y : Fin q → ℝ) : form (Zᵀ*Z) y y≤A*dot y y := by
    rw [gz]
    have e : form (diagonal w) y y=∑ j,w j*(y j*y j) := by
      unfold form
      apply sum_congr rfl
      intro i _
      simp [Matrix.diagonal_apply,mul_comm]
      ring
    rw [e,dot,mul_sum]
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right _ (mul_self_nonneg _)
    exact hvOrder (show k+(0:ℕ)≤k+j.val by omega)
  let D : Square k := diagonal (fun j => v (j.castAdd q))
  have split : Xᵀ*X = W*D*Wᵀ+Z*Zᵀ := by
    rw [hG,zt]
    ext i j
    rw [pairtail_orient_entry,Fin.sum_univ_add]
    simp [W,U,D,w,k,Matrix.mul_apply,Matrix.diagonal_apply,mul_ite,transpose_apply]
  obtain ⟨I,hI,C,hCW,hLoss⟩ := css_head_tail_all W Z hW hWZ A (hv _) tailCap
  let R := (inclusion I)ᵀ
  let H := (1:Square (k+q))-C*R
  have hHW : H*W=0 := by
    rw [show H=1-C*R from rfl,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,
      show C*(R*W)=W from hCW,sub_self]
  have set : X.submatrix id (Subtype.val : I → Fin (k+q))=X*inclusion I := by
    change _ = X*(1:Square (k+q)).submatrix (Equiv.refl _) Subtype.val
    rw [mul_submatrix_one]
    rfl
  have t : X-(X.submatrix id (Subtype.val : I → Fin (k+q)))*Cᵀ=X*Hᵀ := by
    rw [set]
    simp only [H,transpose_sub,transpose_mul,transpose_one,Matrix.mul_sub,
      Matrix.mul_one,R,transpose_transpose,Matrix.mul_assoc]
  have err : trialLoss X I Cᵀ =
      ((Z-C*(R*Z))ᵀ*(Z-C*(R*Z))).trace := by
    unfold trialLoss
    rw [t]
    change ((X*Hᵀ)ᵀ*(X*Hᵀ)).trace=_
    rw [transpose_mul,transpose_transpose,
      show H*Xᵀ*(X*Hᵀ)=H*(Xᵀ*X)*Hᵀ by simp only [Matrix.mul_assoc],
      split,Matrix.mul_add,←Matrix.mul_assoc H,←Matrix.mul_assoc H,hHW,
      Matrix.zero_mul,Matrix.zero_mul,zero_add]
    have e : H*(Z*Zᵀ)*Hᵀ=(H*Z)*(H*Z)ᵀ := by simp only [transpose_mul,Matrix.mul_assoc]
    rw [e,trace_mul_comm]
    simp only [H,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc]
  have hProj := (projection_loss_isLeast X I).choose_spec.2 Cᵀ
  refine ⟨I,hI,hProj.trans (err.le.trans ?_)⟩
  simpa [gz,trace_diagonal,w,A] using hLoss

#print axioms css_projection_oriented
end VolumePaper.CSSEnd
