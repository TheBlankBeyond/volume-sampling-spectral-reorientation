import VolumePaper.UniversalPadding
import VolumePaper.UniversalBlock

namespace VolumePaper.Model
open Matrix Finset PairTail
open scoped BigOperators

private theorem oriented_inverse_gap {r : ℕ} (v : Fin r → ℝ) (hv : ∀ i, 0<v i)
    (Q : Square r) (hQ : Orthogonal Q) (L : ℝ) (hL : 0<L) (hle : ∀ i, v i ≤ L) :
    ((orientation v Q)⁻¹-L⁻¹ • 1).PosSemidef := by
  have h : (diagonal (fun i => (v i)⁻¹-L⁻¹)).PosSemidef :=
    posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (inv_anti₀ (hv i) (hle i)))
  have hg := h.mul_mul_conjTranspose_same Q
  change (Q*diagonal (fun i => (v i)⁻¹-L⁻¹)*Q.transpose).PosSemidef at hg
  have hd : diagonal (fun i => (v i)⁻¹-L⁻¹) = diagonal (fun i => (v i)⁻¹)-L⁻¹ • (1 : Square r) := by
    rw [Matrix.smul_one_eq_diagonal,←diagonal_sub]
  rw [hd,Matrix.mul_sub,Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,Matrix.smul_mul,
    show Q*Q.transpose=1 from mul_eq_one_comm.mp hQ] at hg
  rw [inverse_orientation Q hQ v (fun i => (hv i).ne')]
  exact hg

/-- Padding by any family of isolated spectral entries at least as large as
the core entries preserves the protective maximin of the core. -/
theorem universal_padding_split {n r a s : ℕ} (hr : s ≤ r) (hna : n = r+a)
    (e : (Fin r ⊕ Fin a) ≃ Fin n) (v : Fin n → ℝ) (hv : ∀ i, 0<v i)
    (L : ℝ) (hL : 0<L) (hl : ∀ i : Fin r, v (e (.inl i)) ≤ L)
    (hh : ∀ i : Fin a, L ≤ v (e (.inr i))) :
    x (fun i : Fin r => v (e (.inl i))) s ≤ x v (a+s) := by
  classical
  let d (i : Fin r) := v (e (.inl i))
  conv_lhs => unfold x
  apply csSup_le
  · exact ⟨_,1,by simp [Orthogonal,Parseval],rfl⟩
  rintro _ ⟨Q,hQ,rfl⟩
  let K := orientation d Q
  let R := {z | ∃ J : Finset (Fin r), J.card=s ∧ z=residual K J}
  have hf : R.Finite := (Set.finite_range (residual K)).subset (by
    rintro _ ⟨J,_,rfl⟩; exact ⟨J,rfl⟩)
  change sInf R ≤ _
  apply x_lower_of_orientation (by omega) v hv (universal_block e Q) (universal_block_orthogonal e Q hQ)
  intro I hI
  let A := universal_left e Iᶜ
  let B := universal_right e Iᶜ
  have hab : A.card+B.card=r-s := by
    have h:=universal_card_parts e Iᶜ
    rw [card_compl,Fintype.card_fin,hI] at h
    exact h.trans (by omega)
  obtain ⟨T,hAT,_,hT⟩ := Finset.exists_subsuperset_card_eq (A.subset_univ)
    (show A.card ≤ r-s by omega) (show r-s ≤ (univ : Finset (Fin r)).card by simp)
  have hc : Tᶜ.card=s := by rw [card_compl,Fintype.card_fin,hT]; omega
  have hlo := csInf_le hf.bddBelow (show residual K Tᶜ ∈ R from ⟨Tᶜ,hc,rfl⟩)
  have hTr : residual K Tᶜ=(principal K⁻¹ T)⁻¹.trace :=
    congrArg (fun J : Finset (Fin r) => (principal K⁻¹ J)⁻¹.trace) (compl_compl T)
  rw [hTr] at hlo
  have hK := orientation_posDef d (fun i => hv _) Q hQ
  have hbound := inverse_trace_subset_bound K⁻¹ hK.inv L hL
    (oriented_inverse_gap d (fun i => hv _) Q hQ L hL hl) hAT
  have hsingle : (B.card:ℝ)*L ≤ ∑ j ∈ B, v (e (.inr j)) := by
    simpa using sum_le_sum (s:=B) (fun j _ => hh j)
  have delta : (T.card:ℝ) - A.card = B.card := by
    have eq : A.card+B.card=T.card := hab.trans hT.symm
    exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (eq.symm.trans (Nat.add_comm _ _)))
  rw [delta] at hbound
  rw [universal_block_residual e Q hQ v hv]
  exact hlo.trans (hbound.trans (add_le_add le_rfl hsingle))

/-- The literal padding comparison for the trailing r spectral coordinates
after isolating the leading a coordinates. -/
theorem universal_padding (a r s : ℕ) (hr : s<r) (v : Fin (a+r) → ℝ)
    (hv : ∀ i, 0<v i) (hmono : Antitone v) :
    x (fun i : Fin r => v (i.natAdd a)) s ≤ x v (a+s) := by
  let e := (Equiv.sumComm (Fin r) (Fin a)).trans (@finSumFinEquiv a r)
  let z : Fin r := ⟨0,by omega⟩
  apply universal_padding_split hr.le (Nat.add_comm a r) e v hv (v (z.natAdd a)) (hv _)
  · intro i; apply hmono
    change (z.natAdd a).val ≤ (i.natAdd a).val
    simp [z,Fin.val_natAdd]
  · intro i; apply hmono
    change (i.castAdd r).val ≤ (z.natAdd a).val
    simp only [Fin.val_castAdd,Fin.val_natAdd,z]
    omega

#print axioms universal_padding
end VolumePaper.Model
