import VolumePaper.PairTailFull
import VolumePaper.PairSharp
import Mathlib.Analysis.Matrix.Order

namespace VolumePaper.CSSEnd
open Matrix VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Matrix

/-- Exact completion of two remaining head directions on real physical
rows, controlling the Frobenius norm of the rectangular tail interpolant. -/
theorem pair_completion {n q : ℕ} (V : RMat n 2) (Z : RMat n q)
    (hV : Parseval V) (hVZ : Vᵀ*Z=0) (A : ℝ) (hA : 0≤A)
    (hS : 0<(Z*Zᵀ).trace)
    (ray : ∀ w, form (Z*Zᵀ) w w ≤ A*dot w w) :
    ∃ i j : Fin n, i≠j ∧
      ∃ C : Square 2, C*(V.submatrix ![i,j] id)=1 ∧
        let E := C*(Z.submatrix ![i,j] id)
        (E*Eᵀ).trace ≤ (4*(Z*Zᵀ).trace+2*A)/3 := by
  classical
  let T := Z*Zᵀ
  have hT : T.PosSemidef := by
    simpa only [T,conjTranspose,star_trivial] using posSemidef_self_mul_conjTranspose Z
  have hZT : Zᵀ*V=0 := by
    simpa only [transpose_mul,transpose_transpose,transpose_zero] using congrArg Matrix.transpose hVZ
  have ker : T*V=0 := by simp [T,Matrix.mul_assoc,hZT]
  have hker (j : Fin 2) : form T (V · j) (V · j)=0 := by
    unfold form
    apply Finset.sum_eq_zero
    intro a _
    have H := congrArg (fun M : RMat n 2 => M a j) ker
    change (∑ b,T a b*V b j)=0 at H
    simp only [← Finset.mul_sum,H,mul_zero]
  have orth (i j : Fin 2) : dot (V · i) (V · j) = if i=j then 1 else 0 :=
    PairSharp.gram_entries hV i j
  obtain ⟨i,j,hij,hdet,bound⟩ := covariance_pair (V · 0) (V · 1) T A
    (by simpa using orth 0 0) (by simpa using orth 1 1) (by simpa using orth 0 1)
    hA hS (fun i => hT.diag_nonneg) (by simp [hker]) ray
  let s := V i 0*V j 1-V i 1*V j 0
  have hs : s≠0 := hdet
  let C : Square 2 := !![V j 1/s,-V i 1/s;-V j 0/s,V i 0/s]
  have exactHead : C*(V.submatrix ![i,j] id)=1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply,Fin.sum_univ_two,submatrix_apply,id_eq] <;>
      simp [C] <;> field_simp [hs] <;> dsimp [s] <;> ring
  refine ⟨i,j,hij,C,exactHead,?_⟩
  let ZP := Z.submatrix ![i,j] id
  have gram : ZP*ZPᵀ=T.submatrix ![i,j] ![i,j] := by ext a b; rfl
  have hTT : Tᵀ=T := by simp [T,transpose_mul]
  have sym : T j i=T i j := congrFun (congrFun hTT i) j
  have f : ((C*ZP)*(C*ZP)ᵀ).trace =
      ((V j 0^2+V j 1^2)*T i i + (V i 0^2+V i 1^2)*T j j -
        2*(V i 0*V j 0+V i 1*V j 1)*T i j)/s^2 := by
    rw [transpose_mul,show (C*ZP)*(ZPᵀ*Cᵀ)=(C*(ZP*ZPᵀ))*Cᵀ by
      simp only [Matrix.mul_assoc],gram]
    simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.mul_apply,
      transpose_apply,submatrix_apply]
    simp [C,sym]
    field_simp [hs]
    <;> ring
  change ((C*ZP)*(C*ZP)ᵀ).trace ≤ (4*T.trace+2*A)/3
  rw [f]
  linarith only [bound]

#print axioms pair_completion
end VolumePaper.CSSEnd
