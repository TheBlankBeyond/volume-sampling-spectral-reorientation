import VolumePaper.MultiEndOrder

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

noncomputable def two_orient {n r a : ℕ} (e : (Fin r ⊕ Fin a) ≃ Fin n)
    (Q : Square r) (P : Square a) : Square n :=
  (fromBlocks Q 0 0 P).submatrix e.symm e.symm

theorem two_orient_orthogonal {n r a : ℕ} (e : (Fin r ⊕ Fin a) ≃ Fin n)
    (Q : Square r) (P : Square a) (hQ : Orthogonal Q) (hP : Orthogonal P) :
    Orthogonal (two_orient e Q P) := by
  unfold Orthogonal Parseval two_orient
  rw [transpose_submatrix,submatrix_mul_equiv,fromBlocks_transpose,fromBlocks_multiply]
  simp [show Qᵀ*Q=1 from hQ,show Pᵀ*P=1 from hP,fromBlocks_one]

theorem two_orient_blocks {n r a : ℕ} (e : (Fin r ⊕ Fin a) ≃ Fin n)
    (Q : Square r) (P : Square a) (v : Fin n → ℝ) :
    orientation v (two_orient e Q P) =
      (fromBlocks (orientation (fun i => v (e (.inl i))) Q) 0 0
        (orientation (fun i => v (e (.inr i))) P)).submatrix e.symm e.symm := by
  let w (i : Fin r) := v (e (.inl i))
  let u (i : Fin a) := v (e (.inr i))
  have E : diagonal v=(fromBlocks (diagonal w) 0 0 (diagonal u)).submatrix e.symm e.symm := by
    rw [fromBlocks_diagonal]
    ext i j
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    cases i <;> cases j <;> simp [w,u,Matrix.submatrix_apply,diagonal_apply]
  rw [orientation,two_orient,E,transpose_submatrix,submatrix_mul_equiv,submatrix_mul_equiv]
  simp only [fromBlocks_multiply,fromBlocks_transpose,Matrix.zero_mul,Matrix.mul_zero,
    add_zero,zero_add,transpose_zero,orientation,w,u]

/-- Reserve an arbitrary number of positive heads and isolate every other
inactive coordinate. If the proposed harmonic cost times the reserve sum
of reciprocals does not exceed its population, missing one reserve row
pays this cost. The empty reserve admits any positive proposed cost. -/
theorem harmonic_reserve {p u : ℕ} (v : Fin (p+u) → ℝ) (hv : ∀ i,0<v i)
    (d : ℝ) (hd : 0<d) (hmean : d*(∑ i : Fin p,(v (i.castAdd u))⁻¹) ≤ p) :
    ∃ P : Square (p+u), Orthogonal P ∧
      ∀ i : Fin p,d ≤ (((orientation v P)⁻¹) (i.castAdd u) (i.castAdd u))⁻¹ := by
  by_cases hp : 0<p
  · let w (i : Fin p) := (v (i.castAdd u))⁻¹
    let a := (∑ i,w i)/(p:ℝ)
    have pp : (0:ℝ)<p := by exact_mod_cast hp
    have hao : (∑ i,w i)=(p:ℝ)*a := by dsimp only [a]; field_simp
    obtain ⟨Q,hQ,eq⟩ := orientation_constant_diagonal w a hao
    let e := @finSumFinEquiv p u
    let P := universal_block e Q
    have hP := universal_block_orthogonal e Q hQ
    refine ⟨P,hP,?_⟩
    intro i
    have hi : (orientation v P)⁻¹ (i.castAdd u) (i.castAdd u) = a := by
      rw [inverse_orientation P hP v (fun j => (hv j).ne'),universal_block_orientation]
      change (fromBlocks (orientation w Q) 0 0
        (diagonal (fun j : Fin u => (v (j.natAdd p))⁻¹))).submatrix e.symm e.symm
          (e (.inl i)) (e (.inl i)) = _
      simpa [Matrix.submatrix_apply] using eq i
    rw [hi]
    have hapos : 0<a := div_pos
      (sum_pos (fun j _ => inv_pos.mpr (hv _)) ⟨i,mem_univ i⟩) pp
    rw [←one_div,le_div_iff₀ hapos]
    change d*((∑ i : Fin p,(v (i.castAdd u))⁻¹)/(p:ℝ)) ≤ 1
    rw [←mul_div_assoc,div_le_one pp]
    exact hmean
  · exact ⟨1,by simp [Orthogonal,Parseval],fun i => False.elim (hp (Nat.zero_lt_of_lt i.isLt))⟩

/-- Lift a protective active orientation to the physical game in any ordering
of the prescribed spectrum. Every omitted reserve row costs d, while the
remaining alternative retains at least s-l active rows. -/
theorem reserve_lifts_active {n r s p u l k : ℕ} (hn : n=r+(p+u))
    (hk : k≤n) (hcount : s+u ≤ n-k+l)
    (e : (Fin r ⊕ Fin (p+u)) ≃ Fin n) (v : Fin n → ℝ) (hv : ∀ i,0<v i)
    (d L : ℝ) (hd : 0<d)
    (hmean : d*(∑ i : Fin p,(v (e (.inr (i.castAdd u))))⁻¹) ≤ p)
    (active : ∃ Q : Square r, Orthogonal Q ∧ ∀ A : Finset (Fin r), s≤A.card+l →
      L ≤ (principal (orientation (fun j => v (e (.inl j))) Q)⁻¹ A)⁻¹.trace) :
    min d L ≤ x v k := by
  classical
  let w (i : Fin r) := v (e (.inl i))
  let z (i : Fin (p+u)) := v (e (.inr i))
  obtain ⟨Q,hQ,hactive⟩ := active
  obtain ⟨P,hP,hres⟩ := harmonic_reserve z (fun _ => hv _) d hd hmean
  let O := two_orient e Q P
  have hO := two_orient_orthogonal e Q P hQ hP
  let K := orientation v O
  have hK := orientation_posDef v hv O hO
  have split : K⁻¹ = (fromBlocks (orientation w Q)⁻¹ 0 0
      (orientation z P)⁻¹).submatrix e.symm e.symm := by
    dsimp only [K,O]
    rw [inverse_orientation _ hO v (fun j => (hv j).ne'),
      inverse_orientation Q hQ w (fun j => (hv _).ne'),
      inverse_orientation P hP z (fun j => (hv _).ne'),two_orient_blocks]
  apply x_lower_of_orientation hk v hv O hO
  intro I hi
  let A := universal_left e Iᶜ
  let B := universal_right e Iᶜ
  by_cases hit : ∃ i : Fin p, e (.inr (i.castAdd u)) ∈ Iᶜ
  · obtain ⟨i,hmem⟩ := hit
    let j := e (.inr (i.castAdd u))
    have entry : K⁻¹ j j=(orientation z P)⁻¹ (i.castAdd u) (i.castAdd u) := by
      simp [split,j,Matrix.submatrix_apply]
    have low : d ≤ (K⁻¹ j j)⁻¹ := by rw [entry]; exact hres i
    apply (min_le_left _ _).trans (low.trans ?_)
    exact (single_le_sum (s:=Iᶜ) (f:=fun x => (K⁻¹ x x)⁻¹)
      (fun x _ => (inv_pos.mpr (hK.inv.diag_pos (i:=x))).le) hmem).trans
        (reciprocal_diagonal_sum_le_residual K hK I)
  · have noleft : universal_left (@finSumFinEquiv p u) B=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i h
      exact hit ⟨i,(mem_filter.mp (mem_filter.mp h).2).2⟩
    have parts := universal_card_parts (@finSumFinEquiv p u) B
    rw [noleft,card_empty,zero_add] at parts
    have hb : B.card≤u := by
      rw [←parts]
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    have counts := universal_card_parts e Iᶜ
    change A.card+B.card = _ at counts
    rw [card_compl,Fintype.card_fin,hi] at counts
    let en : A ↪ (Iᶜ : Finset (Fin n)) := ⟨fun j =>
      ⟨e (.inl j.val),(mem_filter.mp j.property).2⟩,fun i j h => by
        have eq := congrArg (fun x : (Iᶜ : Finset (Fin n)) => x.val) h
        exact Subtype.ext (Sum.inl.inj (e.injective eq))⟩
    have block : (principal K⁻¹ Iᶜ).submatrix en en = principal (orientation w Q)⁻¹ A := by
      ext i j
      simp [principal,Matrix.submatrix_apply,en,split]
    have h := inverse_trace_on_subset (principal K⁻¹ Iᶜ)
      (hK.inv.submatrix (Subtype.val_injective (p:=fun j => j ∈ Iᶜ))) en
    rw [block] at h
    exact (min_le_right _ _).trans ((hactive A (by omega)).trans h)

#print axioms harmonic_reserve
#print axioms reserve_lifts_active
end VolumePaper.MultiEnd
