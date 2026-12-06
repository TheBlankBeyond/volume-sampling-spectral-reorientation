import VolumePaper.MultiEndSubsetTraceFloor

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators
noncomputable section

theorem prefix_subgame_trace_floor {n r a k : ℕ} (hk : k≤r) (hn : n=r+a)
    (e : (Fin r ⊕ Fin a) ≃ Fin n) (v : Fin n → ℝ) (hv : ∀ i,0<v i)
    (c : ℝ) (cp : 0<c) (floor : ∀i,c≤v i) :
    x (fun i => v (e (.inl i))) k+(a:ℝ)*c ≤ x v k := by
  classical
  let w (i : Fin r) := v (e (.inl i))
  apply (le_sub_iff_add_le).mp
  conv_lhs => unfold x
  apply csSup_le
  · exact ⟨_,1,by simp [Orthogonal,Parseval],rfl⟩
  rintro _ ⟨Q,hQ,rfl⟩
  apply (le_sub_iff_add_le).mpr
  let K := orientation w Q
  have hK := orientation_posDef w (fun i => hv _) Q hQ
  let costs := {z | ∃ J : Finset (Fin r), J.card=k ∧ z=residual K J}
  have hf : costs.Finite := (Set.finite_range (residual K)).subset
    (by rintro _ ⟨J,_,rfl⟩; exact ⟨J,rfl⟩)
  have hC : (c • (1 : Square r)).PosDef := Matrix.PosDef.one.smul cp
  have floorK : (K-c • 1).PosSemidef := by
    have P : (orientation (fun i => w i-c) Q).PosSemidef :=
      (Matrix.posSemidef_diagonal_iff.mpr (fun i=>sub_nonneg.mpr (floor _))).mul_mul_conjTranspose_same Q
    have d : diagonal (fun i => w i-c)=diagonal w-c • (1 : Square r) := by
      ext i j
      by_cases eq : i=j <;> simp [Matrix.diagonal_apply,Matrix.one_apply,eq]
    simpa only [K,orientation,d,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      mul_one,show Q*Qᵀ=1 from mul_eq_one_comm.mp hQ] using P
  have inv := inverse_difference_psd hC hK floorK
  have invEq : (c • (1 : Square r))⁻¹=(c⁻¹) • (1 : Square r) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,mul_inv_cancel₀ cp.ne',one_smul]
  rw [invEq] at inv
  apply x_lower_of_orientation (by omega) v hv (universal_block e Q)
    (universal_block_orthogonal e Q hQ)
  intro I hi
  let A := universal_left e Iᶜ
  let B := universal_right e Iᶜ
  have count := universal_card_parts e Iᶜ
  change A.card+B.card=_ at count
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
  have AP := hK.inv.submatrix (Subtype.val_injective (p:=fun i=>i∈A))
  have cA : (c⁻¹ • (1 : Matrix A A ℝ)-principal K⁻¹ A).PosSemidef := by
    have H := inv.submatrix (Subtype.val : A→Fin r)
    convert H using 1
    ext i j
    simp [K,principal,Matrix.one_apply]
  have AA : ((principal K⁻¹ A)⁻¹-c • (1 : Matrix A A ℝ)).PosSemidef := by
    have H := inverse_difference_psd AP (Matrix.PosDef.one.smul (inv_pos.mpr cp)) cA
    have E : (c⁻¹ • (1 : Matrix A A ℝ))⁻¹=c • (1 : Matrix A A ℝ) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.smul_mul,Matrix.mul_smul,one_mul,smul_smul,inv_mul_cancel₀ cp.ne',one_smul]
    rwa [E] at H
  have hs := inverse_trace_subset_floor (principal K⁻¹ A) AP inc c (fun i => by
    have p := AA.diag_nonneg (i:=i)
    simpa using p)
  change (principal K⁻¹ J)⁻¹.trace+c*((Fintype.card A:ℝ)-Fintype.card J)≤_ at hs
  have countR : (A.card:ℝ)+(B.card:ℝ)=(a:ℝ)+(J.card:ℝ) := by
    exact_mod_cast (show A.card+B.card=a+J.card by omega)
  simp only [Fintype.card_coe] at hs
  have sums : (B.card:ℝ)*c≤∑i∈B,v (e (.inr i)) := by
    simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s:=B) (fun i _=>floor (e (.inr i))))
  rw [universal_block_residual e Q hQ v hv]
  nlinarith only [hs,hlo,sums,congrArg (c*·) countR]

#print axioms prefix_subgame_trace_floor
end
end VolumePaper.MultiEnd
