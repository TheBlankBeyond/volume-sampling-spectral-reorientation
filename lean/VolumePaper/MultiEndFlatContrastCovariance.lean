import VolumePaper.MultiEndFlatContrastGroups
import VolumePaper.MultiEndOrder

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- Exact decomposition of the rescaled physical inverse covariance into
the group-constant and group-contrast matrices, at arbitrary group sizes. -/
theorem flat_inverse_components {N n : ℕ} (np : 0<N) (d : Fin N→ℕ)
    (e : (Σi,Fin (d i+1))≃Fin n) (f : (Fin N⊕(Σi,Fin (d i)))≃Fin n)
    (v : Fin n→ℝ) (vp : ∀j,0<v j) (O : Square n) (ort : Orthogonal O) (W : Square N)
    (P : ∀i,Square (d i+1))
    (signals : ∀i a j,O (e ⟨i,a⟩) (f (.inl j))=P i a 0*W i j)
    (on : ∀i a j,O (e ⟨i,a⟩) (f (.inr ⟨i,j⟩))=P i a j.succ)
    (off : ∀i j,i≠j → ∀a z,O (e ⟨i,a⟩) (f (.inr ⟨j,z⟩))=0)
    (flat : ∀i a,P i a 0=(sqrt (d i+1:ℕ))⁻¹)
    (limit : ∀i a j,(P i a j)^2≤2/(d i+1:ℕ)) :
    let tag (j : Fin n) := (e.symm j).1
    let scale (j : Fin n) := sqrt (N:ℝ)*sqrt (d (tag j)+1:ℕ)
    let axis (i : Fin N) := (v (f (.inl i)))⁻¹
    let weights (i : Fin N) (j : Fin (d i)) := (v (f (.inr ⟨i,j⟩)))⁻¹
    ∃E : Square n,E.PosSemidef ∧
      (∀i j,tag i≠tag j → E i j=0) ∧
      (∀i,E i i≤2*N*∑j,weights (tag i) j) ∧
      diagonal scale*(orientation v O)⁻¹*diagonal scale=
        (N:ℝ) • ((orientation axis W).submatrix tag tag)+E := by
  classical
  let tag (j : Fin n) := (e.symm j).1
  let scale (j : Fin n) := sqrt (N:ℝ)*sqrt (d (tag j)+1:ℕ)
  let axis (i : Fin N) := (v (f (.inl i)))⁻¹
  let weights (i : Fin N) (j : Fin (d i)) := (v (f (.inr ⟨i,j⟩)))⁻¹
  let C : Matrix (Fin n) (Σi,Fin (d i)) ℝ := fun a j=>scale a*O a (f (.inr j))
  let D := diagonal (fun j : Σi,Fin (d i)=>weights j.1 j.2)
  let E := C*D*Cᵀ
  have dn : D.PosSemidef := posSemidef_diagonal_iff.mpr (fun j=>(inv_pos.mpr (vp _)).le)
  have ps : E.PosSemidef := dn.mul_mul_conjTranspose_same C
  have row (i a) : tag (e ⟨i,a⟩)=i := by simp [tag]
  have sq (i : Fin N) : 0<(d i+1:ℕ) := Nat.zero_lt_succ _
  have ep (i a j) : scale (e ⟨i,a⟩)*O (e ⟨i,a⟩) (f (.inl j))=sqrt (N:ℝ)*W i j := by
    rw [signals,flat,show scale (e ⟨i,a⟩)=sqrt (N:ℝ)*sqrt (d i+1:ℕ) by simp [scale,row]]
    have h := (sqrt_pos.mpr (by exact_mod_cast sq i : 0<((d i+1:ℕ):ℝ))).ne'
    field_simp
  have eval (a b : Fin n) : E a b=∑j : Σi,Fin (d i),C a j*weights j.1 j.2*C b j := by
    rw [show E=C*D*Cᵀ from rfl,Matrix.mul_apply]
    simp only [D,Matrix.mul_diagonal,Matrix.transpose_apply]
  change ∃E : Square n,E.PosSemidef ∧ (∀i j,tag i≠tag j → E i j=0) ∧
    (∀i,E i i≤2*N*∑j,weights (tag i) j) ∧ diagonal scale*(orientation v O)⁻¹*diagonal scale=
      (N:ℝ) • ((orientation axis W).submatrix tag tag)+E
  refine ⟨E,ps,?_,?_,?_⟩
  · intro a b distinct
    obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective a
    obtain ⟨⟨j,y⟩,rfl⟩ := e.surjective b
    rw [row,row] at distinct
    rw [eval]; apply sum_eq_zero; rintro ⟨g,p⟩ _
    by_cases eq : i=g
    · subst g; simp only [C,off j i distinct.symm,mul_zero]
    · simp only [C,off i g eq,mul_zero,zero_mul]
  · intro a
    obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective a
    rw [eval,Fintype.sum_sigma,Finset.sum_eq_single i]
    · rw [row,show (2:ℝ)*N*∑j,weights i j=∑j,(2*N)*weights i j by rw [mul_sum]]
      apply sum_le_sum; intro j _
      have b := mul_le_mul_of_nonneg_left (limit i x j.succ) (inv_pos.mpr (vp (f (.inr ⟨i,j⟩)))).le
      change weights i j*(P i x j.succ)^2≤weights i j*(2/(d i+1:ℕ)) at b
      simp only [C,on,scale,row]
      have h := mul_le_mul_of_nonneg_left b (mul_nonneg (Nat.cast_nonneg N : 0≤(N:ℝ)) (Nat.cast_nonneg (d i+1)))
      have psq := sq_sqrt (Nat.cast_nonneg N : 0≤(N:ℝ))
      have qs := sq_sqrt (Nat.cast_nonneg (d i+1) : 0≤((d i+1:ℕ):ℝ))
      have hr : 0<((d i+1:ℕ):ℝ) := by exact_mod_cast sq i
      calc _=(sqrt (N:ℝ))^2*(sqrt (d i+1:ℕ))^2*(weights i j*(P i x j.succ)^2) := by ring
           _=(N:ℝ)*(d i+1:ℕ)*(weights i j*(P i x j.succ)^2) := by rw [psq,qs]
           _≤_ := h
           _=_ := by field_simp
    · intro j _ neq; apply sum_eq_zero; intro z _
      simp [C,off i j neq.symm]
    · simp
  · rw [inverse_orientation O ort v (fun i=>(vp i).ne')]
    ext a b
    obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective a
    obtain ⟨⟨j,y⟩,rfl⟩ := e.surjective b
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.add_apply,Matrix.smul_apply,
      Matrix.submatrix_apply,row,row,pairtail_orient_entry,pairtail_orient_entry,eval]
    rw [←f.sum_comp,Fintype.sum_sum_type,mul_add,add_mul]
    congr 1
    · simp only [mul_sum,sum_mul,smul_eq_mul]
      apply sum_congr rfl; intro g _
      have hi := ep i x g
      have hj := ep j y g
      change _= (N:ℝ)*(W i g*axis g*W j g)
      calc _=(scale (e ⟨i,x⟩)*O (e ⟨i,x⟩) (f (.inl g)))*axis g*
          (scale (e ⟨j,y⟩)*O (e ⟨j,y⟩) (f (.inl g))) := by dsimp [axis]; ring
           _=(sqrt (N:ℝ))^2*(W i g*axis g*W j g) := by rw [hi,hj]; ring
           _=_ := by rw [sq_sqrt (Nat.cast_nonneg N : 0≤(N:ℝ))]
    · simp only [mul_sum,sum_mul]
      apply sum_congr rfl; intro g _; dsimp only [C,weights]; ring

#print axioms flat_inverse_components
end VolumePaper.MultiEnd
