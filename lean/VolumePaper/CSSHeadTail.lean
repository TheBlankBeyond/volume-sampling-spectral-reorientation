import VolumePaper.CSSCoreUpper
import VolumePaper.CSSHeadSplit
import VolumePaper.CSSPartialDerivative

namespace VolumePaper.CSSEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Matrix

/-- The refined coefficient for one physical orthogonal head/tail
decomposition with positive tail mass. The cardinality is exactly d+2,
and the selected-column interpolant fits every one of the head columns. -/
theorem css_head_tail {n d q : ℕ} (W : RMat n (d+2)) (Z : RMat n q)
    (hW : Parseval W) (hWZ : Wᵀ*Z=0)
    (A : ℝ) (hA : 0≤A) (hcap : ∀ y,form (Zᵀ*Z) y y≤A*dot y y)
    (hs : 0<(Zᵀ*Z).trace) :
    ∃ I : Finset (Fin n), I.card=d+2 ∧
      ∃ C : Matrix (Fin n) I ℝ,
        let R := (inclusion I)ᵀ
        C*(R*W)=W ∧
        let M := Z-C*(R*Z)
        (Mᵀ*M).trace≤((d:ℝ)+3)*(Zᵀ*Z).trace-2/3*((Zᵀ*Z).trace-A) := by
  classical
  obtain ⟨H,hH,hP⟩ := css_partial_head_cost W Z hW hWZ (k:=d+2) (by omega) (by simp)
  have hh : H.card=d := by simpa using hH
  let e : Fin d ≃ H := Fintype.equivOfCardEq (by simpa using hh.symm)
  let Wₕ := W.submatrix (Subtype.val ∘ e) id
  let Zₕ := Z.submatrix (Subtype.val ∘ e) id
  let S := principal (W*Wᵀ) H
  let T := principal (Z*Zᵀ) H
  have gS : Wₕ*Wₕᵀ=S.submatrix e e := by ext i j; rfl
  have gT : Zₕ*Zₕᵀ=T.submatrix e e := by ext i j; rfl
  have hdet : (Wₕ*Wₕᵀ).det≠0 := by
    rw [gS,det_submatrix_equiv_self]
    exact hP.1
  have tr : (((Wₕ*Wₕᵀ)⁻¹*(Zₕ*Zₕᵀ))).trace = (S⁻¹*T).trace := by
    rw [gS,gT,inv_submatrix_equiv,submatrix_mul_equiv]
    exact e.sum_comp (fun i : H => (S⁻¹*T) i i)
  obtain ⟨Q,hQ,hfit,hz,hgram⟩ := split_head_row_space Wₕ hdet
  let W' := W*Q
  let U := W'.submatrix id (Fin.castAdd 2)
  let V := W'.submatrix id (Fin.natAdd d)
  have hW' : Parseval W' := by
    change (W*Q)ᵀ*(W*Q)=1
    rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Wᵀ W Q,
      show Wᵀ*W=1 from hW,Matrix.one_mul]
    exact hQ
  have hW'Z : W'ᵀ*Z=0 := by
    rw [show W'=W*Q from rfl,transpose_mul,Matrix.mul_assoc,hWZ,Matrix.mul_zero]
  have entries (i j : Fin (d+2)) :
      (∑ a, W' a i*W' a j) = if i=j then 1 else 0 := by
    have h := congrArg (fun M : Square (d+2) => M i j) hW'
    simpa [Matrix.mul_apply,Matrix.one_apply] using h
  have hU : Parseval U := by
    ext i j
    simpa [U,Matrix.mul_apply,Matrix.one_apply,Fin.castAdd_inj] using entries (i.castAdd 2) (j.castAdd 2)
  have hV : Parseval V := by
    ext i j
    simpa [V,Matrix.mul_apply,Matrix.one_apply,Fin.natAdd_inj] using entries (i.natAdd d) (j.natAdd d)
  have hVU : Vᵀ*U=0 := by
    ext i j
    have ne : i.natAdd d ≠ j.castAdd 2 := by
      intro h
      have H := congrArg Fin.val h
      change d+i.val=j.val at H
      have := j.isLt
      omega
    simpa [V,U,Matrix.mul_apply,ne] using entries (i.natAdd d) (j.castAdd 2)
  have hUZ : Uᵀ*Z=0 := by
    ext i j
    exact congrArg (fun M : RMat (d+2) q => M (i.castAdd 2) j) hW'Z
  have hVZ : Vᵀ*Z=0 := by
    ext i j
    exact congrArg (fun M : RMat (d+2) q => M (i.natAdd d) j) hW'Z
  let M := U.submatrix (Subtype.val ∘ e) id
  have mg : M*Mᵀ=Wₕ*Wₕᵀ := hgram
  have zero (i : Fin n) (hi : i∈H) (j : Fin 2) : V i j=0 := by
    let x := e.symm ⟨i,hi⟩
    have ex := congrArg (fun A : RMat d 2 => A x j) hz
    change W' (e x).val (j.natAdd d)=0 at ex
    simpa [V,x] using ex
  have fitCost : ((M⁻¹*Zₕ)ᵀ*(M⁻¹*Zₕ)).trace≤(d:ℝ)*(Zᵀ*Z).trace/3 := by
    rw [partial_fit_trace_eq,mg,tr]
    simpa using hP.2
  obtain ⟨I,hI,C,hCU,hCV,herr⟩ := physical_css_after_partial_fit U V Z hU hV hVU hUZ hVZ
    A hA hcap hs H e zero hfit fitCost
  refine ⟨I,hI,C,?_,herr⟩
  let R := (inclusion I)ᵀ
  have fit : C*(R*W')=W' := by
    ext i j
    obtain ⟨j,rfl⟩ := (@finSumFinEquiv d 2).surjective j
    rcases j with a | b
    · exact congrArg (fun M : RMat n d => M i a) hCU
    · exact congrArg (fun M : RMat n 2 => M i b) hCV
  have H := congrArg (fun M : RMat n (d+2) => M*Qᵀ) fit
  have hQ' : Q*Qᵀ=1 := mul_eq_one_comm.mp hQ
  change C*(R*(W*Q))*Qᵀ=(W*Q)*Qᵀ at H
  simp only [Matrix.mul_assoc,hQ',Matrix.mul_one] at H
  exact H

#print axioms css_head_tail
end VolumePaper.CSSEnd
