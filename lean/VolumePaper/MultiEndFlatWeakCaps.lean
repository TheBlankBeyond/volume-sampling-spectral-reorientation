import VolumePaper.MultiEndOrder

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- The sum of the bridge and contrast noises has a bounded diagonal on all
physical rows and the same operator bound on each one-per-group selection. -/
theorem flat_weak_noise_caps {N n : ℕ} (tag : Fin n→Fin N) (B : Square N) (E : Square n)
    {a c d : ℝ} (an : 0≤a) (bp : B.PosSemidef) (cap : (c • (1 : Square N)-B).PosSemidef)
    (ep : E.PosSemidef) (off : ∀i j,tag i≠tag j → E i j=0) (diag : ∀i,E i i≤d) :
    let T := a • B.submatrix tag tag+E
    T.PosSemidef ∧ (∀i,T i i≤a*c+d) ∧ ∀{s : ℕ} (z : Fin s→Fin n),
      Function.Injective (tag ∘ z) → ((a*c+d) • (1 : Square s)-T.submatrix z z).PosSemidef := by
  let T := a • B.submatrix tag tag+E
  refine ⟨((bp.submatrix tag).smul an).add ep,?_,?_⟩
  · intro i
    have lo := cap.diag_nonneg (i:=tag i)
    have h : B (tag i) (tag i)≤c := by simpa using lo
    exact add_le_add (mul_le_mul_of_nonneg_left h an) (diag i)
  · intro s z inj
    let g := tag ∘ z
    have h : (c • (1 : Square s)-B.submatrix g g).PosSemidef := by
      have h := cap.submatrix g
      convert h using 1
      ext i j
      have eq : tag (z i)=tag (z j) ↔ i=j := inj.eq_iff
      simp [Matrix.submatrix_apply,Matrix.one_apply,g,eq]
    have diagG : (d • (1 : Square s)-E.submatrix z z).PosSemidef := by
      have ds : d • (1 : Square s)-E.submatrix z z=diagonal (fun i=>d-E (z i) (z i)) := by
        ext i j; by_cases eq : i=j
        · subst j; simp
        · have neq : tag (z i)≠tag (z j) := fun same=>eq (inj same)
          simp [diagonal_apply,one_apply,eq,off _ _ neq]
      rw [ds]
      exact posSemidef_diagonal_iff.mpr (fun i=>sub_nonneg.mpr (diag (z i)))
    have both := (h.smul an).add diagG
    change ((a*c+d) • (1 : Square s)-T.submatrix z z).PosSemidef
    convert both using 1
    ext i j
    simp only [T,g,Matrix.submatrix_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Function.comp_apply,smul_eq_mul]
    ring

#print axioms flat_weak_noise_caps
end VolumePaper.MultiEnd
