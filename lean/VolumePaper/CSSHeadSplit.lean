import VolumePaper.DetFourScaling
import VolumePaper.FrameExtension

namespace VolumePaper.CSSEnd
open Matrix VolumePaper.Model VolumePaper.DetFour
open scoped BigOperators

/-- Real orthogonal splitting of the head relative to any already chosen
full-row-rank partial observation block. It preserves the physical Gram
and leaves exactly two head directions with zero loading on those rows. -/
theorem split_head_row_space {s : ℕ} (A : RMat s (s+2)) (hA : (A*Aᵀ).det≠0) :
    ∃ Q : Square (s+2), Orthogonal Q ∧
      let M := (A*Q).submatrix id (Fin.castAdd 2)
      let W := (A*Q).submatrix id (Fin.natAdd s)
      M.det≠0 ∧ W=0 ∧ M*Mᵀ=A*Aᵀ := by
  classical
  obtain ⟨T,hT,hG⟩ := whiten Aᵀ (by simpa using hA)
  let G := Aᵀ*T
  let e₀ : Fin s ↪ Fin (s+2) := ⟨Fin.castAdd 2,Fin.castAdd_injective s 2⟩
  let e₁ : Fin 2 ↪ Fin (s+2) := ⟨Fin.natAdd s,Fin.natAdd_injective 2 s⟩
  obtain ⟨Q,hQ,GQ⟩ := extend_parseval e₀ G hG
  let F := Q.submatrix id e₁
  have first : Q.submatrix id e₀=G := by ext i j; exact GQ i j
  have prod (d : ℕ) (e : Fin d → Fin (s+2)) :
      (A*Q).submatrix id e=A*(Q.submatrix id e) := by
    ext i j
    rfl
  have cross : Gᵀ*F=0 := by
    rw [←first]
    ext i j
    have H := congrArg (fun M : Square (s+2) => M (e₀ i) (e₁ j)) hQ
    have hne : e₀ i≠e₁ j := by
      intro he
      have eq := congrArg Fin.val he
      change i.val=s+j.val at eq
      have := i.isLt
      omega
    simpa [F, Matrix.mul_apply,Matrix.one_apply,hne] using H
  have zero : A*F=0 := by
    change (Aᵀ*T)ᵀ*F=0 at cross
    rw [transpose_mul,transpose_transpose,Matrix.mul_assoc] at cross
    have H : Tᵀ⁻¹*(Tᵀ*(A*F))=Tᵀ⁻¹*(0:RMat s 2) :=
      congrArg (fun M : RMat s 2 => Tᵀ⁻¹*M) cross
    have hTd : Tᵀ.det ≠ 0 := by rwa [det_transpose]
    rw [←Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hTd),
      Matrix.one_mul,Matrix.mul_zero] at H
    exact H
  refine ⟨Q,hQ,?_,?_,?_⟩
  · rw [show (A*Q).submatrix id (Fin.castAdd 2)=(A*Aᵀ)*T by
      rw [prod,show Fin.castAdd 2 = ⇑e₀ from rfl,first]; exact (Matrix.mul_assoc A Aᵀ T).symm]
    rw [det_mul]
    exact mul_ne_zero hA hT
  · exact (prod 2 e₁).trans zero
  · have qQ : Q*Qᵀ=1 := mul_eq_one_comm.mp hQ
    have E : (A*Q)*(A*Q)ᵀ=A*Aᵀ := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, qQ, Matrix.one_mul]
    rw [←E]
    ext i j
    have off (a : Fin s) (b : Fin 2) : (A*Q) a (Fin.natAdd s b)=0 := by
      have H := congrArg (fun X : RMat s 2 => X a b) ((prod 2 e₁).trans zero)
      exact H
    change (∑ a : Fin s, (A*Q) i (Fin.castAdd 2 a)*(A*Q) j (Fin.castAdd 2 a)) =
      ∑ a : Fin (s+2), (A*Q) i a * (A*Q) j a
    rw [Fin.sum_univ_add]
    simp [off]

#print axioms split_head_row_space
end VolumePaper.CSSEnd
