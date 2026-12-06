import VolumePaper.FixedEndChartMinors
import VolumePaper.SchurResidualFidelity
import VolumePaper.UniversalAttainment
import Mathlib.LinearAlgebra.Matrix.SchurComplement

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
noncomputable section

private def insertEquivalence {n : ℕ} {I : Finset (Fin n)} {j : Fin n} (hj : j∉I) :
    (I ⊕ Unit) ≃ (insert j I : Finset (Fin n)) :=
  Equiv.ofBijective (fun t => match t with
    | .inl i => ⟨i.val,mem_insert_of_mem i.property⟩
    | .inr _ => ⟨j,mem_insert_self _ _⟩) (by
    constructor
    · intro a b e
      have eq := congrArg Subtype.val e
      cases a with
      | inl a =>
        cases b with
        | inl b => exact congrArg Sum.inl (Subtype.ext eq)
        | inr b =>
          change a.val=j at eq
          exact False.elim (hj (eq ▸ a.property))
      | inr a =>
        cases b with
        | inl b =>
          change j=b.val at eq
          exact False.elim (hj (eq.symm ▸ b.property))
        | inr b => congr
    · intro i
      by_cases eq : i.val=j
      · exact ⟨.inr (),Subtype.ext eq.symm⟩
      · exact ⟨.inl ⟨i.val,(mem_insert.mp i.property).resolve_left eq⟩,rfl⟩)

private theorem expanded_principal_determinant {n : ℕ} (K : Square n) (hp : K.PosDef)
    (I : Finset (Fin n)) (j : Fin n) (hj : j∉I) :
    (principal K (insert j I)).det=(principal K I).det*
      (K-K.submatrix id (Subtype.val : I→Fin n)*(principal K I)⁻¹*
        K.submatrix (Subtype.val : I→Fin n) id) j j := by
  let e := insertEquivalence hj
  let A := principal K I
  let B : Matrix I Unit ℝ := fun i _ => K i.val j
  let C : Matrix Unit I ℝ := fun _ i => K j i.val
  let D : Matrix Unit Unit ℝ := fun _ _ => K j j
  have m : (principal K (insert j I)).submatrix e e=fromBlocks A B C D := by
    ext a b
    cases a <;> cases b <;> rfl
  have u : IsUnit A := (hp.submatrix (Subtype.val_injective (p:=fun i => i∈I))).isUnit
  letI := u.invertible
  have k := Matrix.det_submatrix_equiv_self e (principal K (insert j I))
  rw [m,Matrix.det_fromBlocks₁₁ A B C D,invOf_eq_nonsing_inv,
    Matrix.det_unique (D-C*A⁻¹*B)] at k
  rw [←k]
  congr 1

/-- An actual positive-definite selected block and its one-column
extensions realize exactly the physical Schur trace ratio. -/
theorem principal_extensions_residual {n : ℕ} (K : Square n) (hp : K.PosDef)
    (I : Finset (Fin n)) :
    (∑ j∈Iᶜ,(principal K (insert j I)).det)=
      (principal K I).det*residual K I := by
  let S := K-K.submatrix id (Subtype.val : I→Fin n)*(principal K I)⁻¹*
    K.submatrix (Subtype.val : I→Fin n) id
  have zero (j : Fin n) (hj : j∈I) : S j j=0 := by
    let t : I := ⟨j,hj⟩
    let A := principal K I
    have u : A.det≠0 := (hp.submatrix (Subtype.val_injective (p:=fun i => i∈I))).det_pos.ne'
    have e : (K.submatrix id (Subtype.val : I→Fin n)*A⁻¹) j=(1 : Matrix I I ℝ) t := by
      funext b
      change (A*A⁻¹) t b=(1 : Matrix I I ℝ) t b
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr u)]
    change (K j j-((K.submatrix id (Subtype.val : I→Fin n)*A⁻¹)*
      K.submatrix (Subtype.val : I→Fin n) id) j j)=0
    rw [Matrix.mul_apply,e]
    simp [Matrix.one_apply,t]
  have tr : (∑ j∈Iᶜ,S j j)=residual K I := by
    rw [←VolumePaper.PairTail.schur_trace_eq_residual K hp I]
    change _=∑ j,S j j
    rw [←sum_add_sum_compl I (fun j => S j j),sum_eq_zero zero,zero_add]
  rw [←tr,mul_sum]
  exact sum_congr rfl (fun j hj => expanded_principal_determinant K hp I j (mem_compl.mp hj))

def chartExtensionSum {n : ℕ} (H I : Finset (Fin n)) (w : Fin n→ℝ) (O : Square n) : ℝ :=
  ∑ j∈Iᶜ,chartPrincipal H (insert j I) w O

theorem chart_extension_sum_physical {n : ℕ} (H I : Finset (Fin n)) (w : Fin n→ℝ)
    (hw : ∀ i,0<w i) (O : Square n) (hO : Orthogonal O) :
    chartExtensionSum H I w O=
      chartPrincipal H I w O*residual (orientation (chartSpectrum H w) O) I := by
  let ev := chartSpectrum H w
  let K := orientation ev O
  have pos : K.PosDef := orientation_posDef ev (fun j => by
    dsimp only [ev,chartSpectrum]
    split <;> first | exact hw j | exact inv_pos.mpr (hw j)) O hO
  simp only [chartExtensionSum,chart_principal_physical H _ w (fun i _ => (hw i).ne'),←mul_sum]
  change (∏ i∈H,w i)*(∑ j∈Iᶜ,(principal K (insert j I)).det)=_
  rw [principal_extensions_residual _ pos,mul_assoc]

/-- The manuscript's polynomial superlevel predicate has the exact
unrestricted physical orientation and subset semantics on every
positive chart. No ratio or selected determinant vanishes here. -/
theorem chart_superlevel_positive {n : ℕ} (H : Finset (Fin n)) (hk : H.card<n)
    (w : Fin n→ℝ) (hw : ∀ i,0<w i) (b : ℝ) :
    b≤rho (chartSpectrum H w) H.card ↔ ∃ O : Square n,Orthogonal O ∧
      ∀ I : Finset (Fin n),I.card=H.card →
        b*((H.card:ℝ)+1)*chartCoefficient H w (H.card+1)*chartPrincipal H I w O≤
          chartCoefficient H w H.card*chartExtensionSum H I w O := by
  let a := chartSpectrum H w
  let k := H.card
  let E := chartCoefficient H w k
  let Q := chartCoefficient H w (k+1)
  have ap i : 0<a i := by
    dsimp only [a,chartSpectrum]
    split <;> first | exact hw i | exact inv_pos.mpr (hw i)
  have ep : 0<E := by
    unfold E
    rw [chart_coefficient_physical H w (fun i _ => (hw i).ne')]
    exact mul_pos (prod_pos (fun i _ => hw i)) (universal_elementary_positive hk.le a ap)
  have qp : 0<Q := by
    unfold Q
    rw [chart_coefficient_physical H w (fun i _ => (hw i).ne')]
    exact mul_pos (prod_pos (fun i _ => hw i)) (universal_elementary_positive (by omega) a ap)
  have ym : y a k=((k:ℝ)+1)*Q/E := by
    dsimp only [E,Q,a]
    rw [chart_coefficient_physical H w (fun i _ => (hw i).ne'),
      chart_coefficient_physical H w (fun i _ => (hw i).ne'),y]
    have den : 0<∏ i∈H,w i := prod_pos (fun i _ => hw i)
    have ep' := (universal_elementary_positive hk.le a ap).ne'
    change ((k:ℝ)+1)*elementary a (k+1)/elementary a k =
      ((k:ℝ)+1)*((∏ i∈H,w i)*elementary a (k+1))/((∏ i∈H,w i)*elementary a k)
    field_simp [den.ne',ep'] <;> ring
  have yp : 0<y a k := by rw [ym]; positivity
  have translate (O : Square n) (hO : Orthogonal O) (I : Finset (Fin n)) :
      b*((k:ℝ)+1)*Q*chartPrincipal H I w O ≤ E*chartExtensionSum H I w O ↔
        b*y a k≤residual (orientation a O) I := by
    have pos : 0<chartPrincipal H I w O := by
      rw [chart_principal_physical H I w (fun i _ => (hw i).ne')]
      exact mul_pos (prod_pos (fun i _ => hw i))
        ((orientation_posDef a ap O hO).submatrix Subtype.val_injective).det_pos
    let P := chartPrincipal H I w O
    let R := residual (orientation a O) I
    rw [chart_extension_sum_physical H I w hw O hO]
    change b*((k:ℝ)+1)*Q*P ≤ E*(P*R) ↔ b*y a k≤R
    rw [show E*(P*R)=(R*E)*P by ring,
      mul_le_mul_iff_left₀ pos,ym,←mul_div_assoc,div_le_iff₀ ep]
    rw [mul_assoc b]
  change b≤x a k/y a k↔_
  rw [le_div_iff₀ yp]
  constructor
  · intro h
    obtain ⟨O,hO,J,hJ,hmax,hmin⟩ := universal_maximin_attained hk.le a ap
    refine ⟨O,hO,fun I hI => (translate O hO I).mpr ?_⟩
    exact (h.trans_eq hmax).trans (hmin I hI)
  · rintro ⟨O,hO,h⟩
    exact x_lower_of_orientation hk.le a ap O hO (b*y a k)
      (fun I hI => (translate O hO I).mp (h I hI))

#print axioms principal_extensions_residual
#print axioms chart_extension_sum_physical
#print axioms chart_superlevel_positive

end
end VolumePaper.FixedEnd
