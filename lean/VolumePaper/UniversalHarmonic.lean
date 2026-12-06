import VolumePaper.UniversalEndpoints
import Mathlib.Data.Matrix.Block

namespace VolumePaper.Model
open Matrix Finset PairTail
open scoped BigOperators

private theorem residual_le_trace {n : ℕ} (K : Square n) (hK : K.PosDef)
    (I : Finset (Fin n)) : residual K I ≤ K.trace := by
  let L := K.submatrix id (Subtype.val : I → Fin n)
  have hP : (principal K I).PosDef := hK.submatrix Subtype.val_injective
  have h := (hP.inv.posSemidef.mul_mul_conjTranspose_same L).trace_nonneg
  have hT : L.conjTranspose = K.submatrix (Subtype.val : I → Fin n) id := by
    rw [show L=K.submatrix id Subtype.val from rfl,conjTranspose_submatrix,hK.isHermitian.eq]
  rw [hT] at h
  rw [← schur_trace_eq_residual K hK I,trace_sub]
  exact sub_le_self _ h

/-- A lower bound uniform over selections for one orientation is a lower
bound for the physical maximin. -/
theorem x_lower_of_orientation {n k : ℕ} (hk : k ≤ n) (ev : Fin n → ℝ)
    (he : ∀ i, 0 < ev i) (O : Square n) (ho : Orthogonal O) (b : ℝ)
    (hb : ∀ I : Finset (Fin n), I.card=k → b ≤ residual (orientation ev O) I) :
    b ≤ x ev k := by
  classical
  obtain ⟨I,hI⟩ := (powersetCard_nonempty.mpr (by simpa using hk) :
    ((univ : Finset (Fin n)).powersetCard k).Nonempty)
  have hi := (mem_powersetCard.mp hI).2
  let R (P : Square n) := {v | ∃ J : Finset (Fin n), J.card=k ∧ v=residual (orientation ev P) J}
  have hnon (P : Square n) : (R P).Nonempty := ⟨_,I,hi,rfl⟩
  have hf (P : Square n) : (R P).Finite :=
    (Set.finite_range (residual (orientation ev P))).subset (by
      rintro _ ⟨J,_,rfl⟩; exact ⟨J,rfl⟩)
  have hlow : b ≤ sInf (R O) := le_csInf (hnon O) (by rintro _ ⟨J,hj,rfl⟩; exact hb J hj)
  apply hlow.trans
  change sInf (R O) ≤ sSup {z | ∃ P : Square n, Orthogonal P ∧ z = sInf (R P)}
  refine le_csSup ?_ (show sInf (R O) ∈ {z | ∃ P : Square n, Orthogonal P ∧ z = sInf (R P)} from ⟨O,ho,rfl⟩)
  refine ⟨∑ i, ev i,?_⟩
  rintro _ ⟨P,hP,rfl⟩
  exact (csInf_le (hf P).bddBelow (show residual (orientation ev P) I ∈ R P from
    ⟨I,hi,rfl⟩)).trans ((residual_le_trace _ (orientation_posDef ev he P hP) I).trans_eq
      (universal_trace_orientation _ P hP))

/-- The reciprocal of each diagonal entry lower-bounds the corresponding
diagonal entry of the inverse of a positive definite real matrix. -/
theorem reciprocal_diag_le_inverse_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (hP : P.PosDef) (i : ι) : (P i i)⁻¹ ≤ P⁻¹ i i := by
  let a := (P i i)⁻¹
  let M := P⁻¹-a • (1 : Matrix ι ι ℝ)
  have hs : M.conjTranspose=M := by
    simp [M,show P⁻¹.transpose=P⁻¹ from hP.inv.isHermitian]
  have h := (hP.posSemidef.mul_mul_conjTranspose_same M).diag_nonneg (i:=i)
  rw [hs] at h
  have hu := (Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit
  have e : M*P*M = P⁻¹ - a • (1 : Matrix ι ι ℝ) - a • (1 : Matrix ι ι ℝ) + (a*a) • P := by
    dsimp only [M]
    rw [Matrix.sub_mul,Matrix.nonsing_inv_mul _ hu, Matrix.smul_mul,Matrix.one_mul,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,Matrix.smul_mul,
      Matrix.mul_nonsing_inv _ hu,Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_smul]
    abel
  rw [e] at h
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply_eq,
    smul_eq_mul,mul_one] at h
  have he : (a*a)*P i i=a := by
    rw [mul_assoc,show a*P i i=1 from inv_mul_cancel₀ hP.diag_pos.ne',mul_one]
  rw [he] at h
  change a ≤ _
  linarith

/-- Every principal inverse trace dominates the sum of its reciprocal diagonal
entries, regardless of the off-diagonal entries. -/
theorem reciprocal_diagonal_sum_le_residual {n : ℕ} (K : Square n) (hK : K.PosDef)
    (I : Finset (Fin n)) : (∑ i ∈ Iᶜ, (K⁻¹ i i)⁻¹) ≤ residual K I := by
  let P := principal K⁻¹ Iᶜ
  have hP : P.PosDef := hK.inv.submatrix Subtype.val_injective
  rw [← sum_coe_sort]
  exact Finset.sum_le_sum (fun i _ => reciprocal_diag_le_inverse_diag P hP i)

private noncomputable def prefixBlock {r s : ℕ} (Q : Square r) : Square (r+s) :=
  (Matrix.fromBlocks Q 0 0 (1 : Square s)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

private theorem prefixBlock_orthogonal {r s : ℕ} (Q : Square r) (hQ : Orthogonal Q) :
    Orthogonal (prefixBlock (s:=s) Q) := by
  unfold Orthogonal Parseval prefixBlock
  rw [transpose_submatrix,submatrix_mul_equiv,fromBlocks_transpose,fromBlocks_multiply]
  simp [show Q.transpose*Q=1 from hQ,fromBlocks_one]

private theorem prefixBlock_diag {r s : ℕ} (v : Fin (r+s) → ℝ) (Q : Square r) :
    ∀ z : Fin r ⊕ Fin s, orientation v (prefixBlock Q) (finSumFinEquiv z) (finSumFinEquiv z) =
      z.elim (fun j => orientation (fun i => v (finSumFinEquiv (Sum.inl i))) Q j j)
        (fun j => v (finSumFinEquiv (Sum.inr j))) := by
  let e := @finSumFinEquiv r s
  intro z
  rw [pairtail_orient_entry]
  rw [← e.sum_comp (fun a => (prefixBlock Q (e z) a * v a) * prefixBlock Q (e z) a),
    Fintype.sum_sum_type]
  cases z with
  | inl z =>
    simp [prefixBlock,e,Matrix.submatrix_apply,pairtail_orient_entry]
  | inr z =>
    simp [prefixBlock,e,Matrix.submatrix_apply,Matrix.one_apply,ite_mul, mul_ite,eq_comm]


/-- The leading harmonic mean, plus the unchanged trailing sum, lower-bounds
the maximin for every decreasing positive spectrum. The tail length t equals
n-k-1, so the statement covers the empty suffix as well. -/
theorem universal_harmonic_prefix (k t : ℕ) (ev : Fin (k+1+t) → ℝ)
    (he : ∀ i, 0 < ev i) (hmono : Antitone ev) :
    (k+1 : ℝ)/(∑ i : Fin (k+1), (ev (i.castAdd t))⁻¹) +
      (∑ j : Fin t, ev (j.natAdd (k+1))) ≤ x ev k := by
  classical
  let e := @finSumFinEquiv (k+1) t
  let p (i : Fin (k+1)) := ev (e (Sum.inl i))
  let q (j : Fin t) := ev (e (Sum.inr j))
  let a := (∑ i, (p i)⁻¹) / (k+1 : ℝ)
  have hk : 0 < (k+1 : ℝ) := by positivity
  have hp : 0 < ∑ i, (p i)⁻¹ := sum_pos (fun i _ => inv_pos.mpr (he _)) univ_nonempty
  have ha : 0<a := div_pos hp hk
  have hsum : (∑ i, (p i)⁻¹) = (k+1 : ℕ)*a := by dsimp [a]; push_cast; field_simp
  obtain ⟨Q,hQ,hdiag⟩ := orientation_constant_diagonal (fun i => (p i)⁻¹) a hsum
  let O := prefixBlock (s:=t) Q
  have ho : Orthogonal O := prefixBlock_orthogonal Q hQ
  let K := orientation ev O
  let w (i : Fin (k+1+t)) := (K⁻¹ i i)⁻¹
  have hw (z : Fin (k+1) ⊕ Fin t) : w (e z) = z.elim (fun _ => a⁻¹) q := by
    dsimp only [w,K]
    rw [inverse_orientation O ho ev (fun i => (he i).ne')]
    have hg := prefixBlock_diag (fun i => (ev i)⁻¹) Q z
    change orientation (fun i => (ev i)⁻¹) O (e z) (e z) = _ at hg
    rw [hg]
    cases z with
    | inl i => exact congrArg Inv.inv (hdiag i)
    | inr j => exact inv_inv _
  have hq (j : Fin t) : q j ≤ a⁻¹ := by
    have hl (i : Fin (k+1)) : q j ≤ p i := by
      apply hmono
      change (i.castAdd t).val ≤ (j.natAdd (k+1)).val
      simp only [Fin.val_castAdd,Fin.val_natAdd]
      omega
    have h' := Finset.sum_le_sum (s:=univ) (fun i _ => inv_anti₀ (he (e (Sum.inr j))) (hl i))
    have hle : a ≤ (q j)⁻¹ := by
      apply (div_le_iff₀ hk).mpr
      simpa [q,Nat.cast_add,mul_comm] using h'
    simpa using inv_anti₀ ha hle
  have hcap (i : Fin (k+1+t)) : w i ≤ a⁻¹ := by
    obtain ⟨z,rfl⟩ := e.surjective i
    rw [hw]
    cases z with
    | inl i => exact le_rfl
    | inr j => exact hq j
  have hall : (∑ i, w i) = (k+1 : ℝ)*a⁻¹ + ∑ j, q j := by
    rw [← e.sum_comp w,Fintype.sum_sum_type]
    simp [hw]
  have htarget : (k+1 : ℝ)/(∑ i : Fin (k+1), (ev (i.castAdd t))⁻¹) = a⁻¹ := by
    dsimp [a,p,e]
    simp
  rw [htarget]
  apply x_lower_of_orientation (by omega) ev he O ho
  intro I hi
  have hi' : (∑ i ∈ I, w i) ≤ k*a⁻¹ := by
    simpa [hi] using Finset.sum_le_sum (s:=I) (fun i _ => hcap i)
  have hsplit := Finset.sum_add_sum_compl I w
  rw [hall] at hsplit
  change a⁻¹ + (∑ j, q j) ≤ _
  apply le_trans _ (reciprocal_diagonal_sum_le_residual K (orientation_posDef ev he O ho) I)
  change _ ≤ ∑ i ∈ Iᶜ, w i
  linarith

#print axioms universal_harmonic_prefix
end VolumePaper.Model
