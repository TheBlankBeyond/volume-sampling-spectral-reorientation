import VolumePaper.MultiEndDirectPhysicalSources

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

noncomputable def directSingleGate {α : Type*} {q : ℕ} [DecidableEq α]
    (obs : Fin q ↪ α) (l : Fin q→ℝ) : Matrix α (Fin q) ℝ :=
  fun x j=>if x=obs j then l j else 0

theorem direct_singleton_local_noise {α : Type*} [Fintype α] [DecidableEq α] {q b r : ℕ}
    (X : Matrix α (Fin b) ℝ) (obs : Fin q ↪ α) (l a : Fin q→ℝ)
    (diag : ∀j,(X*Xᵀ) (obs j) (obs j)=(l j)^2*a j)
    (off : ∀j x,x≠obs j → (X*Xᵀ) (obs j) x=0) (C : Matrix (Fin r) α ℝ) :
    let B := C*directSingleGate obs l
    (B*diagonal a*Bᵀ).trace≤directHS (C*X) := by
  classical
  let S := directSingleGate obs l
  let H := X*Xᵀ
  let cut (x : α) : ℝ := if x∈Set.range obs then 0 else 1
  let W := diagonal cut
  let V := S*diagonal a*Sᵀ
  have vs (j : Fin q) (x : α) : V (obs j) x=l j*a j*(if x=obs j then l j else 0) := by
    rw [show V=S*diagonal a*Sᵀ from rfl,Matrix.mul_apply]
    rw [Finset.sum_eq_single j]
    · simp [Matrix.mul_diagonal,S,directSingleGate]
    · intro i _ ne; simp [Matrix.mul_diagonal,S,directSingleGate,obs.injective.eq_iff,Ne.symm ne]
    · simp
  have vn (x y : α) (hx : x∉Set.range obs) : V x y=0 := by
    have miss (j : Fin q) : x≠obs j := fun h=>hx ⟨j,h.symm⟩
    simp [V,S,Matrix.mul_apply,Matrix.mul_diagonal,directSingleGate,miss]
  have vT : Vᵀ=V := by simp only [V,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]
  have hT : Hᵀ=H := by simp [H]
  have eq : H-V=W*H*Wᵀ := by
    ext x y
    simp only [W,diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.sub_apply]
    by_cases hx : x∈Set.range obs
    · obtain ⟨j,rfl⟩ := hx
      rw [show cut (obs j)=0 from if_pos ⟨j,rfl⟩,zero_mul,zero_mul,vs]
      by_cases hy : y=obs j
      · subst y; rw [if_pos rfl,show H (obs j) (obs j)=_ from diag j];ring
      · rw [if_neg hy,show H (obs j) y=0 from off j y hy];ring
    · rw [vn _ _ hx,show cut x=1 from if_neg hx,sub_zero,one_mul]
      by_cases hy : y∈Set.range obs
      · obtain ⟨j,rfl⟩ := hy
        have ne : x≠obs j := fun h=>hx ⟨j,h.symm⟩
        have z := congrFun (congrFun hT (obs j)) x
        change H x (obs j)=H (obs j) x at z
        rw [z,show H (obs j) x=0 from off j x ne,zero_mul]
      · rw [show cut y=1 from if_neg hy,mul_one]
  have h : (H-V).PosSemidef := by
    rw [eq];exact (posSemidef_self_mul_conjTranspose X).mul_mul_conjTranspose_same W
  have hh := (h.mul_mul_conjTranspose_same C).trace_nonneg
  change 0≤(C*(H-V)*Cᵀ).trace at hh
  rw [Matrix.mul_sub,Matrix.sub_mul,trace_sub] at hh
  convert sub_nonneg.mp hh using 1 <;> simp only [H,V,S,directHS,transpose_mul,Matrix.mul_assoc]

end VolumePaper.MultiEnd



