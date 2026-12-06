import VolumePaper.UniversalPaddingTheorem
import Mathlib.Tactic.NoncommRing

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- Inversion reverses the order of real positive definite matrices. -/
theorem inverse_difference_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hd : (B-A).PosSemidef) : (A⁻¹-B⁻¹).PosSemidef := by
  let M := A⁻¹-B⁻¹
  have hm : M.conjTranspose = M := by
    simp only [M,conjTranspose_sub,hA.inv.isHermitian.eq,hB.inv.isHermitian.eq]
  have pos := (hA.posSemidef.mul_mul_conjTranspose_same M).add
    (hd.mul_mul_conjTranspose_same B⁻¹)
  rw [hm,hB.inv.isHermitian.eq] at pos
  have uA := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have uB := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
  have h1 : M*A = 1-B⁻¹*A := by
    rw [show M=A⁻¹-B⁻¹ from rfl,Matrix.sub_mul,Matrix.nonsing_inv_mul _ uA]
  have h2 : B⁻¹*A*A⁻¹=B⁻¹ := by rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ uA,mul_one]
  rw [h1,Matrix.sub_mul,one_mul,show M=A⁻¹-B⁻¹ from rfl,Matrix.mul_sub,h2,
    Matrix.mul_sub,Matrix.nonsing_inv_mul _ uB,Matrix.sub_mul,one_mul] at pos
  convert pos using 1 <;> abel

/-- The inverse of a positive principal compression is dominated by the
compression of the full inverse. The isometric-column statement also
allows a change of coordinates inside the compressed subspace. -/
theorem compressed_inverse_difference {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (P : Matrix ι κ ℝ) (hP : Pᵀ*P=1) :
    (Pᵀ*A⁻¹*P-(Pᵀ*A*P)⁻¹).PosSemidef := by
  let Q := Pᵀ*A*P
  have hQ : Q.PosDef := by
    apply hA.conjTranspose_mul_mul_same
    intro x y eq
    have h := congrArg (fun z => Pᵀ *ᵥ z) eq
    simpa only [mulVec_mulVec,hP,one_mulVec] using h
  let M := P*Q⁻¹-A⁻¹*P
  have hM : M.conjTranspose = Q⁻¹*Pᵀ-Pᵀ*A⁻¹ := by
    simp only [M,conjTranspose_sub,conjTranspose_mul,hQ.inv.isHermitian.eq,hA.inv.isHermitian.eq]
    rfl
  have pos := hA.posSemidef.conjTranspose_mul_mul_same M
  rw [hM] at pos
  have ua := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have uq := (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit
  have h1 : (Q⁻¹*Pᵀ-Pᵀ*A⁻¹)*A = Q⁻¹*Pᵀ*A-Pᵀ := by
    rw [Matrix.sub_mul,Matrix.mul_assoc Pᵀ,Matrix.nonsing_inv_mul _ ua,Matrix.mul_one]
  have h2 : (Q⁻¹*Pᵀ*A)*(P*Q⁻¹)=Q⁻¹ := by
    calc
      _ = Q⁻¹*Q*Q⁻¹ := by simp only [Q,Matrix.mul_assoc]
      _ = _ := by rw [Matrix.nonsing_inv_mul _ uq,one_mul]
  have h3 : (Q⁻¹*Pᵀ*A)*(A⁻¹*P)=Q⁻¹ := by
    rw [Matrix.mul_assoc,←Matrix.mul_assoc A A⁻¹,Matrix.mul_nonsing_inv _ ua,Matrix.one_mul,
      Matrix.mul_assoc,hP,mul_one]
  rw [h1,show M=P*Q⁻¹-A⁻¹*P from rfl,Matrix.sub_mul,Matrix.mul_sub,h2,h3,
    Matrix.mul_sub,←Matrix.mul_assoc,hP,one_mul,sub_self,zero_sub,neg_sub] at pos
  simpa only [Matrix.mul_assoc,Q] using pos

/-- Dropping physical labels decreases the inverse trace of a positive
principal block, including empty selections. -/
theorem inverse_trace_on_subset {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι ι ℝ) (hA : A.PosDef) (f : κ ↪ ι) :
    (A.submatrix f f)⁻¹.trace ≤ A⁻¹.trace := by
  classical
  let P := (1 : Matrix ι ι ℝ).submatrix id f
  have select (M : Matrix ι ι ℝ) : Pᵀ*M*P = M.submatrix f f := by
    dsimp only [P]
    rw [transpose_submatrix,transpose_one]
    change (1 : Matrix ι ι ℝ).submatrix f (Equiv.refl _) * M *
      (1 : Matrix ι ι ℝ).submatrix (Equiv.refl _) f = _
    rw [one_submatrix_mul,mul_submatrix_one]
    rfl
  have hp : Pᵀ*P=1 := by
    have h := select 1
    rw [Matrix.mul_one] at h
    exact h.trans (by ext i j; simp [Matrix.submatrix_apply,Matrix.one_apply,f.injective.eq_iff])
  have H := compressed_inverse_difference A hA P hp
  rw [select,select] at H
  have summed := H.trace_nonneg
  rw [trace_sub] at summed
  refine (sub_nonneg.mp summed).trans ?_
  change (∑ i, A⁻¹ (f i) (f i)) ≤ ∑ i, A⁻¹ i i
  have bound := sum_le_sum_of_subset_of_nonneg (f:=fun i => A⁻¹ i i)
    (subset_univ (univ.map f)) (fun i _ _ => (hA.inv.diag_pos (i:=i)).le)
  simpa using bound

/-- Isolating an arbitrary suffix of a positive spectrum cannot lower the
maximin at a fixed selection count. No ordering of the suffix is required. -/
theorem prefix_subgame {n r a k : ℕ} (hk : k≤r) (hn : n=r+a)
    (e : (Fin r ⊕ Fin a) ≃ Fin n) (v : Fin n → ℝ) (hv : ∀ i,0<v i) :
    x (fun i => v (e (.inl i))) k ≤ x v k := by
  classical
  let w (i : Fin r) := v (e (.inl i))
  conv_lhs => unfold x
  apply csSup_le
  · exact ⟨_,1,by simp [Orthogonal,Parseval],rfl⟩
  rintro _ ⟨Q,hQ,rfl⟩
  let K := orientation w Q
  have hK := orientation_posDef w (fun i => hv _) Q hQ
  let costs := {z | ∃ J : Finset (Fin r), J.card=k ∧ z=residual K J}
  have hf : costs.Finite := (Set.finite_range (residual K)).subset
    (by rintro _ ⟨J,_,rfl⟩; exact ⟨J,rfl⟩)
  apply x_lower_of_orientation (by omega) v hv (universal_block e Q)
    (universal_block_orthogonal e Q hQ)
  intro I hi
  let A := universal_left e Iᶜ
  let B := universal_right e Iᶜ
  have count := universal_card_parts e Iᶜ
  change A.card+B.card = _ at count
  rw [card_compl,Fintype.card_fin,hi] at count
  have hb : B.card≤a := (card_le_univ B).trans_eq (Fintype.card_fin a)
  obtain ⟨J,hJA,hJ⟩ := exists_subset_card_eq (show r-k ≤ A.card by omega)
  have hc : Jᶜ.card=k := by rw [card_compl,Fintype.card_fin,hJ]; omega
  have hlo := csInf_le hf.bddBelow (show residual K Jᶜ ∈ costs from ⟨_,hc,rfl⟩)
  have jr : residual K Jᶜ = (principal K⁻¹ J)⁻¹.trace :=
    congrArg (fun L : Finset (Fin r) => (principal K⁻¹ L)⁻¹.trace) (compl_compl J)
  rw [jr] at hlo
  let inc : J ↪ A := ⟨fun j => ⟨j.val,hJA j.property⟩,
    fun i j h => Subtype.ext (congrArg (fun z : A => z.val) h)⟩
  have hs : (principal K⁻¹ J)⁻¹.trace ≤ (principal K⁻¹ A)⁻¹.trace :=
    inverse_trace_on_subset (principal K⁻¹ A)
      (hK.inv.submatrix (Subtype.val_injective (p:=fun i => i ∈ A))) inc
  rw [universal_block_residual e Q hQ v hv]
  exact hlo.trans (hs.trans (le_add_of_nonneg_right (sum_nonneg (fun i _ => (hv _).le))))

#print axioms inverse_difference_psd
#print axioms compressed_inverse_difference
#print axioms inverse_trace_on_subset
#print axioms prefix_subgame
end VolumePaper.MultiEnd
