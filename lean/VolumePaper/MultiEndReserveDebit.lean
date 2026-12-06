import VolumePaper.MultiEndActiveBudget

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- The finite inner minimum can be selected at each fixed physical orientation. -/
theorem physical_selection_at_budget {n k : ℕ} (hk : k≤n) (v : Fin n → ℝ)
    (hv : ∀j,0<v j) (O : Square n) (ho : Orthogonal O) :
    ∃I : Finset (Fin n),I.card=k ∧ residual (orientation v O) I≤x v k := by
  classical
  let S := {z | ∃J : Finset (Fin n),J.card=k ∧ z=residual (orientation v O) J}
  have hf : S.Finite := (Set.finite_range (residual (orientation v O))).subset
    (by rintro _ ⟨J,_,rfl⟩; exact ⟨J,rfl⟩)
  obtain ⟨T,_,tc⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin n))) (by simpa using hk)
  have ne : S.Nonempty := ⟨_,T,tc,rfl⟩
  obtain ⟨I,ic,eq⟩ := ne.csInf_mem hf
  refine ⟨I,ic,x_lower_of_orientation hk v hv O ho _ ?_⟩
  intro J jc
  rw [←eq]
  exact csInf_le hf.bddBelow ⟨J,jc,rfl⟩

/-- A harmonic reserve charges every missing reserve row on the same
selection. An active inverse minor can therefore lose at most x/d extra
rows beyond those accounted for by isolated inactive axes. -/
theorem reserve_minor_at_game_budget {n r p u k a : ℕ} (hk : k≤n) (room : a+u≤n-k)
    (e : Fin r ⊕ Fin (p+u) ≃ Fin n) (v : Fin n→ℝ) (hv : ∀j,0<v j)
    (Q : Square r) (ho : Orthogonal Q) {d : ℝ} (dp : 0<d)
    (mean : d*(∑i : Fin p,(v (e (.inr (i.castAdd u))))⁻¹)≤p) :
    ∃J : Finset (Fin r),J.card≤a ∧ d*((a-J.card:ℕ):ℝ)≤x v k ∧
      (principal (orientation (fun j => v (e (.inl j))) Q)⁻¹ J)⁻¹.trace≤x v k := by
  classical
  let w (j : Fin r) := v (e (.inl j))
  let z (j : Fin (p+u)) := v (e (.inr j))
  obtain ⟨P,hP,hres⟩ := harmonic_reserve z (fun _ => hv _) d dp mean
  let O := two_orient e Q P
  have hO := two_orient_orthogonal e Q P ho hP
  let K := orientation v O
  have hK := orientation_posDef v hv O hO
  have split : K⁻¹ = (fromBlocks (orientation w Q)⁻¹ 0 0
      (orientation z P)⁻¹).submatrix e.symm e.symm := by
    dsimp only [K,O]
    rw [inverse_orientation _ hO v (fun j => (hv j).ne'),
      inverse_orientation Q ho w (fun j => (hv _).ne'),
      inverse_orientation P hP z (fun j => (hv _).ne'),two_orient_blocks]
  obtain ⟨I,ic,cost⟩ := physical_selection_at_budget hk v hv O hO
  let A := universal_left e Iᶜ
  let B := universal_right e Iᶜ
  let R := universal_left (@finSumFinEquiv p u) B
  let D := universal_right (@finSumFinEquiv p u) B
  have count := universal_card_parts e Iᶜ
  change A.card+B.card = _ at count
  rw [card_compl,Fintype.card_fin,ic] at count
  have bc : R.card+D.card=B.card := universal_card_parts _ _
  have du : D.card≤u := (card_le_univ _).trans_eq (Fintype.card_fin _)
  let f : Fin p ↪ Fin n := ⟨fun i => e (.inr (i.castAdd u)),
    fun i j h => Fin.ext (congrArg (fun q : Fin (p+u) => q.val) (Sum.inr.inj (e.injective h)))⟩
  have rc : R.map f ⊆ Iᶜ := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact (mem_filter.mp (mem_filter.mp hi).2).2
  have dc : d*(R.card:ℝ)≤x v k := by
    calc d*(R.card:ℝ) = ∑i ∈ R,d := by simp [mul_comm]
         _ ≤ ∑i ∈ R,(K⁻¹ (f i) (f i))⁻¹ := by
           apply sum_le_sum
           intro i _
           simpa [split,f,Matrix.submatrix_apply] using hres i
         _ = ∑j ∈ R.map f,(K⁻¹ j j)⁻¹ := by rw [sum_map]
         _ ≤ ∑j ∈ Iᶜ,(K⁻¹ j j)⁻¹ := sum_le_sum_of_subset_of_nonneg rc
           (fun j _ _ => (inv_pos.mpr (hK.inv.diag_pos (i:=j))).le)
         _ ≤ _ := (reciprocal_diagonal_sum_le_residual K hK I).trans cost
  obtain ⟨J,sub,jc⟩ := exists_subset_card_eq (s:=A) (min_le_right a A.card)
  have missed : a-J.card≤R.card := by omega
  refine ⟨J,by omega,(mul_le_mul_of_nonneg_left (by exact_mod_cast missed) dp.le).trans dc,?_⟩
  let en : J ↪ (Iᶜ : Finset (Fin n)) := ⟨fun j =>
    ⟨e (.inl j.val),(mem_filter.mp (sub j.property)).2⟩,fun i j h => by
      have eq := congrArg (fun x : (Iᶜ : Finset (Fin n)) => x.val) h
      exact Subtype.ext (Sum.inl.inj (e.injective eq))⟩
  have block : (principal K⁻¹ Iᶜ).submatrix en en = principal (orientation w Q)⁻¹ J := by
    ext i j
    simp [principal,Matrix.submatrix_apply,en,split]
  have lower := inverse_trace_on_subset (principal K⁻¹ Iᶜ)
    (hK.inv.submatrix (Subtype.val_injective (p:=fun j => j∈Iᶜ))) en
  rw [block] at lower
  exact lower.trans cost

#print axioms reserve_minor_at_game_budget
end VolumePaper.MultiEnd
