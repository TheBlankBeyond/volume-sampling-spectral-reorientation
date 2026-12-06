import VolumePaper.PairEndDirectBasicMerits

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- Successive Schur complements for a pair through the first pivot, written
directly in the original definition using the omitted principal inverse. -/
theorem pair_through_pivot {m : ℕ} (K : Square (m+2)) (D : Square (m+1)) (i : Fin (m+1))
    (h : (K⁻¹).submatrix Fin.succ Fin.succ=D⁻¹) :
    residual K {0,i.succ}=residual D {i} := by
  let I : Finset (Fin (m+2)) := {0,i.succ}
  let J : Finset (Fin (m+1)) := {i}
  let f (x : ↥Jᶜ) : ↥Iᶜ := ⟨x.val.succ,by
    have neq : x.val≠i := fun e => (mem_compl.mp x.property) (mem_singleton.mpr e)
    simp [I,neq]⟩
  have inj : Function.Injective f := by
    intro x y h
    have eq := congrArg Subtype.val h
    change x.val.succ=y.val.succ at eq
    exact Subtype.ext (Fin.succ_injective _ eq)
  have surj : Function.Surjective f := by
    rintro ⟨z,hz⟩
    have zero : z≠0 := by intro bad; subst z; simp [I] at hz
    obtain ⟨a,rfl⟩ := Fin.exists_succ_eq_of_ne_zero zero
    have mem : a∈Jᶜ := by simpa [I,J] using hz
    exact ⟨⟨a,mem⟩,rfl⟩
  let e := Equiv.ofBijective f ⟨inj,surj⟩
  let F := principal K⁻¹ Iᶜ
  have eq : F.submatrix e e=principal D⁻¹ Jᶜ := by
    ext x y
    exact congrFun (congrFun h x.val) y.val
  change F⁻¹.trace=(principal D⁻¹ Jᶜ)⁻¹.trace
  rw [←eq,inv_submatrix_equiv]
  exact (e.sum_comp (fun j => F⁻¹ j j)).symm

end
end VolumePaper.PairEnd

