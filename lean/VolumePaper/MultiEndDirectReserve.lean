import VolumePaper.MultiEndReserve
import VolumePaper.PairTailLift

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- Harmonic reserve floor for the total squared error of estimating the
reserve eigenmodes from the observed reserve labels. No optimization over
the estimator is assumed. -/
theorem missing_reserve_estimator_cost {p : ℕ}
    (v : Fin p → ℝ) (hv : ∀ i,0<v i) (O : Square p) (hO : Orthogonal O)
    (I : Finset (Fin p)) (j : Fin p) (hj : j ∉ I) (d : ℝ)
    (hdiag : d ≤ ((orientation v O)⁻¹ j j)⁻¹)
    (C : Matrix (Fin p) I ℝ) :
    let E := (1 : Square p) - C*((inclusion I)ᵀ*O)
    d ≤ (E*diagonal v*Eᵀ).trace := by
  classical
  let R := (inclusion I)ᵀ
  let E := (1:Square p)-C*(R*O)
  let H := (1:Square p)-O*C*R
  let K := orientation v O
  have hK := orientation_posDef v hv O hO
  have hmem := mem_compl.mpr hj
  have hres : d ≤ residual K I := hdiag.trans
    ((single_le_sum (s:=Iᶜ) (f:=fun x => (K⁻¹ x x)⁻¹)
      (fun x _ => (inv_pos.mpr (hK.inv.diag_pos (i:=x))).le) hmem).trans
        (reciprocal_diagonal_sum_le_residual K hK I))
  have zero : R*inclusion Iᶜ = 0 := by
    have hR : R = (1:Square p).submatrix Subtype.val id := by
      simp [R,inclusion,transpose_submatrix]
    rw [hR]
    change (1:Square p).submatrix Subtype.val (Equiv.refl _) * inclusion Iᶜ = _
    rw [one_submatrix_mul]
    ext a b
    have ne : (a:Fin p) ≠ (b:Fin p) := fun e => (mem_compl.mp b.property) (e ▸ a.property)
    simp [inclusion,ne]
  have bound := residual_le_full_interpolant hK I H (by
    simp only [H,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,zero,Matrix.mul_zero,sub_zero])
  have he : H*O=O*E := by
    simp only [H,E,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
  have heq : H*K*Hᵀ=(O*E*diagonal v*Eᵀ)*Oᵀ := by
    change H*(O*diagonal v*Oᵀ)*Hᵀ=_
    rw [show H*(O*diagonal v*Oᵀ)*Hᵀ=(H*O)*diagonal v*(H*O)ᵀ by
      simp only [transpose_mul,Matrix.mul_assoc],he,transpose_mul]
    simp only [Matrix.mul_assoc]
  have trace_eq : (H*K*Hᵀ).trace = (E*diagonal v*Eᵀ).trace := by
    rw [heq,trace_mul_comm,show Oᵀ*(O*E*diagonal v*Eᵀ)=(Oᵀ*O)*(E*diagonal v*Eᵀ) by
      simp only [Matrix.mul_assoc],show Oᵀ*O=1 from hO,one_mul]
  exact hres.trans (bound.trans_eq trace_eq)

/-- Uniform realization of the reserve estimator floor on any nonempty
omission, keeping every positive reserve eigenvalue. -/
theorem direct_harmonic_reserve {p : ℕ} (v : Fin p → ℝ) (hv : ∀ i,0<v i)
    (d : ℝ) (hd : 0<d) (hmean : d*(∑ i,(v i)⁻¹)≤p) :
    ∃ O : Square p, Orthogonal O ∧ ∀ I : Finset (Fin p), I ≠ univ →
      ∀ C : Matrix (Fin p) I ℝ,
        let E := (1 : Square p)-C*((inclusion I)ᵀ*O)
        d ≤ (E*diagonal v*Eᵀ).trace := by
  obtain ⟨O,hO,hdiag⟩ := harmonic_reserve (p:=p) (u:=0) v hv d hd (by simpa using hmean)
  refine ⟨O,hO,?_⟩
  intro I hI C
  obtain ⟨j,_,hj⟩ := not_subset.mp (fun h => hI (Subset.antisymm (subset_univ _) h))
  exact missing_reserve_estimator_cost v hv O hO I j hj d (by simpa using hdiag j) C

#print axioms direct_harmonic_reserve
end VolumePaper.MultiEnd
