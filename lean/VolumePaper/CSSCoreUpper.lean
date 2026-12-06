import VolumePaper.CSSPhysicalSelectors
import VolumePaper.CSSFittedTailBound

namespace VolumePaper.CSSEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Matrix

/-- Square completion of a partial physical fit. The hypotheses concern
the chosen partial block; both remaining labels and the final physical
estimator are constructed by the conclusion. -/
theorem physical_css_after_partial_fit {n d q : ℕ}
    (U : RMat n d) (V : RMat n 2) (Z : RMat n q)
    (hU : Parseval U) (hV : Parseval V) (hVU : Vᵀ*U=0)
    (hUZ : Uᵀ*Z=0) (hVZ : Vᵀ*Z=0) (A : ℝ) (hA : 0≤A)
    (hcap : ∀ w,form (Zᵀ*Z) w w≤A*dot w w) (hs : 0<(Zᵀ*Z).trace)
    (H : Finset (Fin n)) (e : Fin d ≃ H) (hz : ∀ a∈H,∀ j,V a j=0)
    (hM : (U.submatrix (Subtype.val ∘ e) id).det≠0)
    (cost : let F := (U.submatrix (Subtype.val ∘ e) id)⁻¹*Z.submatrix (Subtype.val ∘ e) id
      (Fᵀ*F).trace ≤ (d:ℝ)*(Zᵀ*Z).trace/3) :
    ∃ I : Finset (Fin n), I.card=d+2 ∧
      ∃ C : Matrix (Fin n) I ℝ,
        let R := (inclusion I)ᵀ
        C*(R*U)=U ∧ C*(R*V)=V ∧
        let M := Z-C*(R*Z)
        (Mᵀ*M).trace≤((d:ℝ)+3)*(Zᵀ*Z).trace-2/3*((Zᵀ*Z).trace-A) := by
  classical
  let F := (U.submatrix (Subtype.val ∘ e) id)⁻¹*Z.submatrix (Subtype.val ∘ e) id
  let Z' := Z-U*F
  let S := (Zᵀ*Z).trace
  let b := (Fᵀ*F).trace
  have hb : 0≤b := by simpa [b,conjTranspose] using (posSemidef_conjTranspose_mul_self F).trace_nonneg
  have traceZ' : (Z'*Z'ᵀ).trace=S+b := by
    rw [trace_mul_comm]
    exact residual_tail_trace U Z F hU hUZ
  obtain ⟨i,j,hij,Cp,hP,bound⟩ := pair_completion V Z' hV
    (residual_tail_orthogonal U V Z F hVU hVZ) (A+b) (add_nonneg hA hb)
    (by rw [traceZ']; exact add_pos_of_pos_of_nonneg hs hb)
    (fitted_tail_cap U Z F hU hUZ A hA hcap)
  obtain ⟨hi,hj⟩ := completion_pair_disjoint H V hz i j Cp hP
  let I := insert i (insert j H)
  have hH : H.card=d := by simpa using (Fintype.card_congr e).symm
  have hI : I.card=d+2 := by
    simp only [I,card_insert_of_notMem (show i∉insert j H by simp [hij,hi]),
      card_insert_of_notMem hj,hH]
  let e₀ (a : Fin d) : I := ⟨(e a).val,mem_insert_of_mem (mem_insert_of_mem (e a).property)⟩
  let e₁ (a : Fin 2) : I := ⟨![i,j] a,by fin_cases a <;> simp [I]⟩
  let R := (inclusion I)ᵀ
  let L := (1:Matrix I I ℝ).submatrix e₀ id
  let P := (1:Matrix I I ℝ).submatrix e₁ id
  let M := U.submatrix (Subtype.val ∘ e) id
  let B := M⁻¹*L
  let G := Cp*P
  have left (W : RMat n q) : L*(R*W)=W.submatrix (Subtype.val ∘ e) id :=
    physical_subselector I e₀ W
  have lU : L*(R*U)=M := physical_subselector I e₀ U
  have lV : L*(R*V)=0 := by
    rw [show L*(R*V)=V.submatrix (Subtype.val ∘ e) id from physical_subselector I e₀ V]
    ext a j'
    exact hz _ (e a).property j'
  have pV : P*(R*V)=V.submatrix ![i,j] id := physical_subselector I e₁ V
  have pZ : P*(R*Z')=Z'.submatrix ![i,j] id := physical_subselector I e₁ Z'
  have hB : B*(R*U)=1 := by
    rw [show B=M⁻¹*L from rfl,Matrix.mul_assoc,lU, nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)]
  have hBV : B*(R*V)=0 := by rw [show B=M⁻¹*L from rfl,Matrix.mul_assoc,lV,Matrix.mul_zero]
  have hG : G*(R*V)=1 := by rw [show G=Cp*P from rfl,Matrix.mul_assoc,pV,hP]
  have fit : B*(R*Z)=F := by rw [show B=M⁻¹*L from rfl,Matrix.mul_assoc,left]
  obtain ⟨C,cU,cV,err⟩ := compose_css_estimators U V Z I B G hU hV hVU hUZ hVZ hB hBV hG
  change ((Z-C*(R*Z))ᵀ*(Z-C*(R*Z))).trace =
    S+((B*(R*Z))ᵀ*(B*(R*Z))).trace+
      ((G*(R*(Z-U*(B*(R*Z)))))ᵀ*(G*(R*(Z-U*(B*(R*Z)))))).trace at err
  rw [fit] at err
  have second : G*(R*Z')=Cp*(Z'.submatrix ![i,j] id) := by
    rw [show G=Cp*P from rfl,Matrix.mul_assoc,pZ]
  change _ = S+b+((G*(R*Z'))ᵀ*(G*(R*Z'))).trace at err
  rw [second,trace_mul_comm (A:=(Cp*(Z'.submatrix ![i,j] id))ᵀ)] at err
  change (Cp*(Z'.submatrix ![i,j] id)*(Cp*(Z'.submatrix ![i,j] id))ᵀ).trace ≤ _ at bound
  rw [traceZ'] at bound
  refine ⟨I,hI,C,cU,cV,?_⟩
  change ((Z-C*(R*Z))ᵀ*(Z-C*(R*Z))).trace ≤ _
  have dmodel : ((d+2-2:ℕ):ℝ)=d := by simp
  have bound' := css_coefficient_of_completed_trace (k:=d+2) (by omega)
    (by simpa only [dmodel] using cost) bound err.le
  push_cast at bound'
  convert bound' using 1 <;> ring

#print axioms physical_css_after_partial_fit
end VolumePaper.CSSEnd
