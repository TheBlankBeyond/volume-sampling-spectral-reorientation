import VolumePaper.PairEndReserve
import VolumePaper.FixedEndInverseTrial

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
noncomputable section

private def inversePartEquivalence {n r a : ℕ} (e : Fin r ⊕ Fin a ≃ Fin n)
    (J : Finset (Fin n)) : (universal_left e J ⊕ universal_right e J) ≃ J :=
  Equiv.ofBijective (fun z => match z with
    | .inl i => ⟨e (.inl i.val),(mem_filter.mp i.property).2⟩
    | .inr i => ⟨e (.inr i.val),(mem_filter.mp i.property).2⟩) (by
    constructor
    · intro x y h
      have e' := congrArg Subtype.val h
      cases x <;> cases y <;> simpa using e'
    · rintro ⟨u,hu⟩
      obtain ⟨v,rfl⟩ := e.surjective u
      cases v with
      | inl j => exact ⟨.inl ⟨j,mem_filter.mpr ⟨mem_univ _,hu⟩⟩,rfl⟩
      | inr j => exact ⟨.inr ⟨j,mem_filter.mpr ⟨mem_univ _,hu⟩⟩,rfl⟩)

/-- Combining two disjoint oriented inverse spectral blocks preserves the
full physical subset and splits its inverse trace additively. -/
theorem inverse_block_residual {n r a : ℕ} (e : Fin r ⊕ Fin a ≃ Fin n)
    (w : Fin n → ℝ) (hw : ∀ i,0<w i) (Q : Square r) (R : Square a)
    (hQ : Orthogonal Q) (hR : Orthogonal R) :
    ∃ O : Square n,Orthogonal O ∧ ∀ I : Finset (Fin n),
      residual (orientation (fun j => (w j)⁻¹) O) I =
        (principal (orientation (fun j => w (e (.inl j))) Q) (universal_left e Iᶜ))⁻¹.trace+
        (principal (orientation (fun j => w (e (.inr j))) R) (universal_right e Iᶜ))⁻¹.trace := by
  classical
  let Y := fromBlocks Q 0 0 R
  let O := Y.submatrix e.symm e.symm
  have hO : Orthogonal O := by
    unfold Orthogonal Parseval O Y
    rw [transpose_submatrix,submatrix_mul_equiv,fromBlocks_transpose,fromBlocks_multiply]
    simp [show Qᵀ*Q=1 from hQ,show Rᵀ*R=1 from hR,fromBlocks_one]
  let d (j : Fin r) := w (e (.inl j))
  let f (j : Fin a) := w (e (.inr j))
  let K := orientation (fun i => (w i)⁻¹) O
  have split : K⁻¹=(fromBlocks (orientation d Q) 0 0 (orientation f R)).submatrix e.symm e.symm := by
    dsimp only [K]
    rw [inverse_orientation O hO _ (fun i => inv_ne_zero (hw i).ne')]
    have he : diagonal w=(fromBlocks (diagonal d) 0 0 (diagonal f)).submatrix e.symm e.symm := by
      rw [fromBlocks_diagonal]
      ext i j
      obtain ⟨i,rfl⟩ := e.surjective i
      obtain ⟨j,rfl⟩ := e.surjective j
      cases i <;> cases j <;> simp [d,f,Matrix.submatrix_apply,diagonal_apply]
    simp only [inv_inv,orientation,O,he,transpose_submatrix,submatrix_mul_equiv,Y,
      fromBlocks_transpose,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,transpose_zero]
  refine ⟨O,hO,fun I => ?_⟩
  let J := Iᶜ
  let L := universal_left e J
  let M := universal_right e J
  let g := inversePartEquivalence e J
  let A := principal (orientation d Q) L
  let B := principal (orientation f R) M
  let F := principal K⁻¹ J
  have hf : F.submatrix g g=fromBlocks A 0 0 B := by
    have gl (i : L) : (g (.inl i)).val=e (.inl i.val) := rfl
    have gr (i : M) : (g (.inr i)).val=e (.inr i.val) := rfl
    dsimp only [F]
    rw [split]
    ext i j
    cases i <;> cases j <;>
      simp only [principal,Matrix.submatrix_apply,gl,gr,Equiv.symm_apply_apply,
        fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,A,B]
  have ap : A.PosDef := (orientation_posDef d (fun i => hw _) Q hQ).submatrix Subtype.val_injective
  have bp : B.PosDef := (orientation_posDef f (fun i => hw _) R hR).submatrix Subtype.val_injective
  have inv : (fromBlocks A 0 0 B)⁻¹=fromBlocks A⁻¹ 0 0 B⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [fromBlocks_multiply]
    simp [fromBlocks_one,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ap.det_pos.ne'),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr bp.det_pos.ne')]
  have tr := g.sum_comp (fun i => F⁻¹ i i)
  change (F⁻¹.submatrix g g).trace=F⁻¹.trace at tr
  change F⁻¹.trace=A⁻¹.trace+B⁻¹.trace
  rw [←tr,←Matrix.inv_submatrix_equiv,hf,inv]
  change (∑ z : L ⊕ M,fromBlocks A⁻¹ 0 0 B⁻¹ z z)=(∑ z : L,A⁻¹ z z)+∑ z : M,B⁻¹ z z
  rw [Fintype.sum_sum_type]
  rfl

/-- Extends an active inverse orientation by a Schur--Horn reserve. A
uniform active comparator with dummy-row allowance retains its precise
fraction of the total dimension when returned to the physical maximin. -/
theorem inverse_reserve_protection {n r a l : ℕ} (e : Fin r ⊕ Fin a ≃ Fin n)
    (hN : r+a=n) (hl : l≤n) (hr : 0<r) (ha : 0<a)
    (w : Fin n → ℝ) (hw : ∀ i,0<w i) (s : ℝ) (hs : 0<s)
    (cap : (n:ℝ)*((∑ j : Fin a,w (e (.inr j)))/(a:ℝ))≤s)
    (Q : Square r) (hQ : Orthogonal Q) (V : ℝ)
    (core : ∀ J : Finset (Fin r),J.card≤l →
      V≤(principal (orientation (fun i => w (e (.inl i))) Q) J)⁻¹.trace/(r:ℝ)+((l-J.card:ℕ):ℝ)/s) :
    (r:ℝ)/(n:ℝ)*V≤x (fun i => (w i)⁻¹) (n-l)/(n:ℝ) := by
  classical
  let f (j : Fin a) := w (e (.inr j))
  let avg := (∑ j,f j)/(a:ℝ)
  have ap : 0<(a:ℝ) := by exact_mod_cast ha
  have rp : 0<(r:ℝ) := by exact_mod_cast hr
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  letI : Nonempty (Fin a) := Fin.pos_iff_nonempty.mp ha
  have p : 0<avg := div_pos (sum_pos (fun j _ => hw _) univ_nonempty) ap
  obtain ⟨R,hR,hD⟩ := orientation_constant_diagonal f avg (by dsimp [avg]; field_simp [ap.ne'])
  obtain ⟨O,hO,parts⟩ := inverse_block_residual e w hw Q R hQ hR
  apply (le_div_iff₀ np).mpr
  apply x_lower_of_orientation (Nat.sub_le n l) _ (fun _ => inv_pos.mpr (hw _)) O hO
  intro I hI
  let J := Iᶜ
  let L := universal_left e J
  let M := universal_right e J
  have sizes : L.card+M.card=l := by
    rw [show L.card+M.card=J.card from universal_card_parts e J]
    dsimp [J]
    rw [card_compl,Fintype.card_fin,hI]
    omega
  have lsize : L.card≤l := by omega
  have msize : M.card=l-L.card := by omega
  let active := (principal (orientation (fun j => w (e (.inl j))) Q) L)⁻¹.trace
  have low := core L lsize
  change V≤active/(r:ℝ)+((l-L.card:ℕ):ℝ)/s at low
  rw [←msize] at low
  have reserve : (n:ℝ)*(M.card:ℝ)/s≤(principal (orientation f R) M)⁻¹.trace := by
    have hv (i : Fin a) : 0<(f i)⁻¹ := inv_pos.mpr (hw _)
    let Y := orientation (fun i => (f i)⁻¹) R
    have yp : Y.PosDef := orientation_posDef _ hv _ hR
    have yinv : Y⁻¹=orientation f R := by
      rw [show Y=orientation (fun i => (f i)⁻¹) R from rfl,
        inverse_orientation R hR _ (fun i => (hv i).ne')]
      simp
    have floor := reciprocal_diagonal_sum_le_residual Y yp Mᶜ
    rw [Model.residual,compl_compl,yinv] at floor
    simp only [hD,sum_const,nsmul_eq_mul] at floor
    have d : (n:ℝ)/s≤avg⁻¹ := by
      rw [←one_div,div_le_div_iff₀ hs p,mul_comm 1]
      simpa using cap
    apply le_trans _ floor
    rw [mul_comm (n:ℝ),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left d (Nat.cast_nonneg _)
  rw [parts I]
  change ((r:ℝ)/(n:ℝ)*V)*(n:ℝ)≤active+(principal (orientation f R) M)⁻¹.trace
  rw [show (r:ℝ)/(n:ℝ)*V*(n:ℝ)=(r:ℝ)*V by field_simp [np.ne']]
  have h := mul_le_mul_of_nonneg_left low rp.le
  have er : (r:ℝ)*(active/(r:ℝ))=active := by field_simp [rp.ne']
  rw [mul_add,er,←mul_div_assoc] at h
  have nr : (r:ℝ)≤n := by exact_mod_cast (show r≤n by omega)
  have prefer := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right nr (Nat.cast_nonneg M.card)) hs.le
  exact h.trans (add_le_add (le_refl _) (prefer.trans reserve))

#print axioms inverse_reserve_protection

end
end VolumePaper.FixedEnd
