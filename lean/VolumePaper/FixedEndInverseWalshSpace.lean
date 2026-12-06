import VolumePaper.FixedEndInverseWalshBounds

namespace VolumePaper.FixedEnd
open Finset
open scoped BigOperators Classical
noncomputable section

abbrev BinaryCube (a : ℕ) := Fin a → ZMod 2

def characterPrefix {N : ℕ} {A : Type*} (E : Fin N ≃ A) (χ : A → ℝ) (j : ℕ) : ℝ :=
  ∑ i : Fin N,if i.val<j then χ (E i) else 0

private def bitSum (A : Type*) : A ⊕ A ≃ ZMod 2 × A where
  toFun := Sum.elim (fun x => (0,x)) (fun x => (1,x))
  invFun := fun z => if z.1=0 then Sum.inl z.2 else Sum.inr z.2
  left_inv := by intro z; cases z <;> simp
  right_inv := by
    rintro ⟨t,x⟩
    have eq : t=0 ∨ t=1 := by fin_cases t <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases eq with rfl|rfl <;> simp

def joinCube {N a : ℕ} (E H : Fin N ≃ BinaryCube a) :
    Fin (N+N) ≃ BinaryCube (a+1) :=
  finSumFinEquiv.symm.trans ((E.sumCongr H).trans ((bitSum _).trans (Fin.consEquiv (fun _ : Fin (a+1) => ZMod 2))))

theorem join_cube_prefix {N a : ℕ} (E H : Fin N ≃ BinaryCube a)
    (χ : BinaryCube (a+1) → ℝ) (j : ℕ) :
    characterPrefix (joinCube E H) χ j=
      characterPrefix E (fun x => χ (Fin.cons 0 x)) j+
      characterPrefix H (fun x => χ (Fin.cons 1 x)) (j-N) := by
  rw [characterPrefix,Fin.sum_univ_add]
  congr 1
  · unfold characterPrefix
    apply sum_congr rfl
    intro i _
    simp [joinCube,bitSum,Fin.consEquiv]
  · unfold characterPrefix
    apply sum_congr rfl
    intro i _
    change (if (Fin.natAdd N i).val<j then χ (joinCube E H (Fin.natAdd N i)) else 0)=_
    have eq : N+i.val<j ↔ i.val<j-N := by omega
    have val : joinCube E H (Fin.natAdd N i)=Fin.cons 1 (H i) := by
      simp only [joinCube,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd]
      rfl
    rw [val]
    change (if N+i.val<j then _ else _)=_
    simp only [eq]

theorem character_prefix_reindex {M N : ℕ} {A : Type*} (h : M=N) (E : Fin N ≃ A) (χ : A → ℝ) (j : ℕ) :
    characterPrefix ((finCongr h).trans E) χ j=characterPrefix E χ j := by
  subst N
  rfl

end
end VolumePaper.FixedEnd

