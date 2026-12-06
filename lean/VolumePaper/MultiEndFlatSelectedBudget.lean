import VolumePaper.MultiEndRepresentativeCovariance
import VolumePaper.MultiEndAnisotropicGameBudget

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- Local diagonal noise and one-per-group operator noise suffice to compare
the true prescribed-spectrum game to the inverse of its strong covariance. -/
theorem flat_selected_budget {n N k : ℕ} (fit : k≤n) (v : Fin n→ℝ) (vp : ∀j,0<v j)
    (O : Square n) (ort : Orthogonal O) (tag : Fin n→Fin N) (z : Fin n→ℝ) (zp : ∀i,0<z i)
    (G : Square N) (gp : G.PosSemidef) (B : Square n) (bp : B.PosSemidef)
    (phys : diagonal z*(orientation v O)⁻¹*diagonal z=G.submatrix tag tag+B)
    {a d : ℝ} (ap : 0<a) (dp : 0<d) (scale : ∀i,a≤(z i)^2) (diag : ∀i,B i i≤d)
    (cap : ∀{s : ℕ} (h : Fin s→Fin n),Function.Injective (tag ∘ h) →
      (d • (1 : Square s)-B.submatrix h h).PosSemidef) :
    ∃s : ℕ,s≤n-k ∧ ((n-k:ℕ):ℝ)-s≤2*d*(x v k/a) ∧ ∃g : Fin s ↪ Fin N,∀D : ℝ,d≤D →
      (D • (1 : Square s)+G.submatrix g g)⁻¹.trace≤x v k/a := by
  classical
  obtain ⟨I,card,cost⟩ := physical_selection_at_budget fit v vp O ort
  let J := Iᶜ
  let f (i : J) := tag i.val
  let q (i : J) := z i.val
  let F := principal (orientation v O)⁻¹ J
  let T := diagonal q
  let E := principal B J
  let A := G.submatrix f f+E
  have fp : F.PosDef := (orientation_posDef v vp O ort).inv.submatrix Subtype.val_injective
  have eq : T*F*T=A := by
    ext i j
    have h := congrFun (congrFun phys i.val) j.val
    simpa only [T,F,q,A,E,f,principal,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
      Matrix.submatrix_apply] using h
  have pa : A.PosDef := by
    have h := fp.conjTranspose_mul_mul_same (B:=T) (by
      intro x y eq
      funext i
      have h := congrFun eq i
      simpa [T,q,Matrix.mulVec,dotProduct,diagonal_apply,ite_mul,(zp i.val).ne'] using h)
    simpa only [T,diagonal_conjTranspose,star_trivial,Function.comp_def,eq] using h
  have trace : A⁻¹.trace≤x v k/a := by
    apply (le_div_iff₀ ap).mpr
    rw [mul_comm,←eq]
    exact (scaled_inverse_trace F fp q (fun i=>(zp i.val).ne') a (fun i=>scale i.val)).trans cost
  have caps {s} (e : Fin s ↪ J) (inj : Function.Injective (f ∘ e)) :
      (d • (1 : Square s)-E.submatrix e e).PosSemidef := cap (fun i=>(e i).val) inj
  obtain ⟨s,sc,debit,g,bound⟩ := representative_covariance_budget f G gp E
    (bp.submatrix _) pa dp (fun i=>diag i.val) caps
  have size : Fintype.card J=n-k := by simp [J,card_compl,card]
  rw [size] at sc debit
  exact ⟨s,sc,debit.trans (mul_le_mul_of_nonneg_left trace (by positivity)),g,fun D le=>(bound D le).trans trace⟩

#print axioms flat_selected_budget
end VolumePaper.MultiEnd
