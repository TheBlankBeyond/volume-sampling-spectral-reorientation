import VolumePaper.UniversalHarmonic

namespace VolumePaper.Model
open Matrix Finset PairTail
open scoped BigOperators

noncomputable def universal_block {n r a : ℕ} (e : (Fin r ⊕ Fin a) ≃ Fin n) (Q : Square r) :
    Square n := (fromBlocks Q 0 0 (1 : Square a)).submatrix e.symm e.symm

theorem universal_block_orthogonal {n r a : ℕ} (e : (Fin r ⊕ Fin a) ≃ Fin n) (Q : Square r)
    (hq : Orthogonal Q) : Orthogonal (universal_block e Q) := by
  unfold Orthogonal Parseval universal_block
  rw [transpose_submatrix,submatrix_mul_equiv,fromBlocks_transpose,fromBlocks_multiply]
  simp [show Q.transpose*Q=1 from hq,fromBlocks_one]

theorem universal_block_orientation {n r a : ℕ} (e : (Fin r ⊕ Fin a) ≃ Fin n)
    (Q : Square r) (v : Fin n → ℝ) :
    orientation v (universal_block e Q) =
      (fromBlocks (orientation (fun j => v (e (.inl j))) Q) 0 0
        (diagonal (fun j => v (e (.inr j))))).submatrix e.symm e.symm := by
  let B : Matrix (Fin r ⊕ Fin a) (Fin r ⊕ Fin a) ℝ := fromBlocks Q 0 0 (1 : Square a)
  let d₁ (j : Fin r) := v (e (.inl j))
  let d₂ (j : Fin a) := v (e (.inr j))
  let D := fromBlocks (diagonal d₁) 0 0 (diagonal d₂)
  have he : diagonal v=D.submatrix e.symm e.symm := by
    rw [show D=fromBlocks (diagonal d₁) 0 0 (diagonal d₂) from rfl,fromBlocks_diagonal]
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    cases i <;> cases j <;> simp [d₁,d₂,Matrix.submatrix_apply,diagonal_apply]
  change B.submatrix e.symm e.symm * diagonal v * (B.submatrix e.symm e.symm).transpose = _
  rw [he,transpose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]
  simp only [B,D,fromBlocks_transpose,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,Matrix.one_mul,Matrix.mul_one,transpose_one,transpose_zero,d₁,d₂,orientation]

def universal_left {n r a : ℕ} (e : (Fin r ⊕ Fin a) ≃ Fin n) (J : Finset (Fin n)) :
    Finset (Fin r) := univ.filter fun i => e (.inl i) ∈ J

def universal_right {n r a : ℕ} (e : (Fin r ⊕ Fin a) ≃ Fin n) (J : Finset (Fin n)) :
    Finset (Fin a) := univ.filter fun i => e (.inr i) ∈ J

private def combineParts {n r a : ℕ} (e : (Fin r ⊕ Fin a) ≃ Fin n) (J : Finset (Fin n)) :
    universal_left e J ⊕ universal_right e J → J
  | .inl i => ⟨e (.inl i.val),(mem_filter.mp i.property).2⟩
  | .inr i => ⟨e (.inr i.val),(mem_filter.mp i.property).2⟩

private noncomputable def partsEquiv {n r a : ℕ} (e : (Fin r ⊕ Fin a) ≃ Fin n)
    (J : Finset (Fin n)) : (universal_left e J ⊕ universal_right e J) ≃ J :=
  Equiv.ofBijective (combineParts e J) (by
    constructor
    · intro x y h
      have h' := congrArg Subtype.val h
      cases x <;> cases y <;> simpa [combineParts] using h'
    · rintro ⟨u,hu⟩
      obtain ⟨z,rfl⟩ := e.surjective u
      cases z with
      | inl z => exact ⟨.inl ⟨z,mem_filter.mpr ⟨mem_univ _,hu⟩⟩,rfl⟩
      | inr z => exact ⟨.inr ⟨z,mem_filter.mpr ⟨mem_univ _,hu⟩⟩,rfl⟩)

theorem universal_card_parts {n r a : ℕ} (e : (Fin r ⊕ Fin a) ≃ Fin n)
    (J : Finset (Fin n)) : (universal_left e J).card + (universal_right e J).card = J.card := by
  simpa using Fintype.card_congr (partsEquiv e J)

/-- Splitting an arbitrary set of omitted labels between an oriented core and
isolated diagonal coordinates gives their exact additive Schur error. -/
theorem universal_block_residual {n r a : ℕ} (e : (Fin r ⊕ Fin a) ≃ Fin n)
    (Q : Square r) (hQ : Orthogonal Q) (v : Fin n → ℝ) (hv : ∀ i, 0<v i)
    (I : Finset (Fin n)) :
    residual (orientation v (universal_block e Q)) I =
      (principal (orientation (fun j => v (e (.inl j))) Q)⁻¹ (universal_left e Iᶜ))⁻¹.trace +
      ∑ j ∈ universal_right e Iᶜ, v (e (.inr j)) := by
  classical
  let L := universal_left e Iᶜ
  let R := universal_right e Iᶜ
  let g := partsEquiv e Iᶜ
  let d (j : Fin r) := v (e (.inl j))
  let w (j : Fin a) := v (e (.inr j))
  let P := principal (orientation d Q)⁻¹ L
  let D := diagonal (fun j : R => (w j.val)⁻¹)
  let F := principal (orientation v (universal_block e Q))⁻¹ Iᶜ
  have hf : F.submatrix g g = fromBlocks P 0 0 D := by
    dsimp only [F]
    rw [inverse_orientation _ (universal_block_orthogonal e Q hQ) _ (fun i => (hv i).ne'),
      universal_block_orientation]
    dsimp only [P]
    rw [inverse_orientation Q hQ d (fun i => (hv _).ne')]
    have gl (x : L) : (g (.inl x)).val = e (.inl x.val) := rfl
    have gr (x : R) : (g (.inr x)).val = e (.inr x.val) := rfl
    ext x y
    cases x <;> cases y <;>
      simp only [principal,Matrix.submatrix_apply,gl,gr,Equiv.symm_apply_apply,
        fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
        Matrix.zero_apply,D,w,d,diagonal_apply,Subtype.coe_inj]
  let D' := diagonal (fun j : R => w j.val)
  have hD : D*D'=1 := by
    rw [show D=diagonal (fun j : R => (w j.val)⁻¹) from rfl,
      show D'=diagonal (fun j : R => w j.val) from rfl,diagonal_mul_diagonal]
    have h : (fun j : R => (w j.val)⁻¹*w j.val) = fun _ => 1 := funext fun j =>
      inv_mul_cancel₀ (hv _).ne'
    rw [h,diagonal_one]
  have hP : P.PosDef := (orientation_posDef d (fun i => hv _) Q hQ).inv.submatrix Subtype.val_injective
  have hin : (fromBlocks P 0 0 D)⁻¹ = fromBlocks P⁻¹ 0 0 D' := by
    apply Matrix.inv_eq_right_inv
    rw [fromBlocks_multiply]
    simp [hD,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit),fromBlocks_one]
  change F⁻¹.trace = P⁻¹.trace + _
  have htrace := g.sum_comp (fun i => F⁻¹ i i)
  change (F⁻¹.submatrix g g).trace = F⁻¹.trace at htrace
  rw [← htrace,←Matrix.inv_submatrix_equiv,hf,hin]
  change (∑ z : L ⊕ R, fromBlocks P⁻¹ 0 0 D' z z) = (∑ i : L, P⁻¹ i i) + ∑ j ∈ R, w j
  rw [Fintype.sum_sum_type]
  simp only [fromBlocks_apply₁₁,fromBlocks_apply₂₂,D',diagonal_apply_eq,
    Finset.sum_coe_sort R w]

end VolumePaper.Model
