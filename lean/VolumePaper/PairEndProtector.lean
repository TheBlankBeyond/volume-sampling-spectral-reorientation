import VolumePaper.PairEndInverse
import VolumePaper.BoundaryAttainment
import VolumePaper.UniversalBlock

namespace VolumePaper.PairEnd
open VolumePaper.Model VolumePaper.PairTail VolumePaper.Design Matrix Finset
open scoped BigOperators

/-- Domination of inverse spectra bounds every physical inverse principal
trace in the same orientation, at arbitrary positive common scale. -/
theorem spectral_cap_residual {n : ℕ} (w z : Fin n → ℝ) (hw : ∀ i, 0<w i)
    (hz : ∀ i, 0<z i) {b : ℝ} (hb : 0<b) (hcap : ∀ i, w i ≤ b*z i)
    (Q : Square n) (hQ : Orthogonal Q) (J : Finset (Fin n)) :
    b⁻¹ * (principal (orientation z Q) J)⁻¹.trace ≤ (principal (orientation w Q) J)⁻¹.trace := by
  let W := principal (orientation w Q) J
  let Z := principal (orientation z Q) J
  have hW : W.PosDef := (orientation_posDef _ hw Q hQ).submatrix Subtype.val_injective
  have hZ : Z.PosDef := (orientation_posDef _ hz Q hQ).submatrix Subtype.val_injective
  have h := (posSemidef_diagonal_iff.mpr (fun i => sub_nonneg.mpr (hcap i))).mul_mul_conjTranspose_same Q
  have eq : orientation (fun i => b*z i-w i) Q = b • orientation z Q - orientation w Q := by
    ext i j
    simp only [pairtail_orient_entry,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    rw [Finset.mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    ring
  change (orientation (fun i => b*z i-w i) Q).PosSemidef at h
  rw [eq] at h
  have gap : (b • Z-W).PosSemidef := h.submatrix (Subtype.val : J → Fin n)
  have tr := trace_inv_antitone (b • Z) W (hZ.smul hb) hW gap
  rw [inv_smul_real Z hb.ne' hZ.det_pos.ne',trace_smul,smul_eq_mul] at tr
  exact tr

/-- A single orientation of the true positive inverse spectrum protects
every omitted pair once it lies below a rank-two matched envelope. -/
theorem primary_pair_protector {n : ℕ} (hn : 4≤n) (e : Fin 2 ↪ Fin n)
    (w : Fin n → ℝ) (hw : ∀ i, 0<w i) {b t : ℝ} (hb : 0<b) (ht : 0<t)
    (hcap : ∀ i, w i ≤ b*(t + if i ∈ matchedPositions e then 1 else 0)) :
    ∃ Q : Square n, Orthogonal Q ∧ ∀ J : Finset (Fin n), J.card=2 →
      b⁻¹*PairSharp.F (3*(n/3)) t ≤ (principal (orientation w Q) J)⁻¹.trace := by
  classical
  let v := matchedSpectrum e t
  let z (i : Fin n) := t+if i ∈ matchedPositions e then 1 else 0
  have hz (i) : 0<z i := by dsimp [z]; split <;> linarith
  obtain ⟨Q,hQ,hatt⟩ := matched_numerator_attained e (k:=n-2) (by omega) ht
  refine ⟨Q,hQ,?_⟩
  intro J hJ
  let I := Jᶜ
  have hI : I.card=n-2 := by simp [I,card_compl,hJ]
  have hfin : {v' | ∃ L : Finset (Fin n), L.card=n-2 ∧ v'=residual (orientation v Q) L}.Finite :=
    (Set.finite_range (residual (orientation v Q))).subset (by rintro _ ⟨L,_,rfl⟩; exact ⟨L,rfl⟩)
  have val := (PairSharp.omission_bounds hn e ht).1
  rw [hatt] at val
  have lower := val.trans (csInf_le hfin.bddBelow ⟨I,hI,rfl⟩)
  have hi : (orientation v Q)⁻¹ = orientation z Q := by
    rw [inverse_orientation Q hQ v (fun i => inv_ne_zero (hz i).ne')]
    simp [v,matchedSpectrum,z]
  change _ ≤ (principal (orientation v Q)⁻¹ Iᶜ)⁻¹.trace at lower
  rw [hi,show Iᶜ=J by simp [I]] at lower
  exact (mul_le_mul_of_nonneg_left lower (inv_nonneg.mpr hb.le)).trans
    (spectral_cap_residual w z hw hz hb hcap Q hQ J)

/-- A prescribed core orientation is compatible with an equalized positive
reserve. Any omitted pair meeting the reserve already costs at least the
reciprocal of the reserve's average inverse weight. -/
theorem core_reserve_protector {n r a : ℕ} (hn : 2≤n) (ha : 0<a) (E : (Fin r ⊕ Fin a) ≃ Fin n)
    (w : Fin n → ℝ) (hw : ∀ i, 0<w i)
    (Q : Square r) (hQ : Orthogonal Q) (L : ℝ)
    (hcore : ∀ J : Finset (Fin r), J.card=2 →
      L ≤ (principal (orientation (fun i => w (E (.inl i))) Q) J)⁻¹.trace) :
    min L ((a:ℝ)/(∑ i : Fin a, w (E (.inr i)))) ≤ x (fun i => (w i)⁻¹) (n-2) := by
  classical
  let d := fun i : Fin r => w (E (.inl i))
  let f := fun i : Fin a => w (E (.inr i))
  let avg := (∑ i, f i)/(a:ℝ)
  have ha' : 0<(a:ℝ) := by exact_mod_cast ha
  haveI : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  have hmass : 0<∑ i, f i := sum_pos (fun i _ => hw _) univ_nonempty
  have havg : 0<avg := div_pos hmass ha'
  obtain ⟨H,hH,hdiag⟩ := orientation_constant_diagonal f avg (by dsimp [avg]; field_simp)
  let R := fromBlocks Q 0 0 H
  let O := R.submatrix E.symm E.symm
  have hO : Orthogonal O := by
    unfold Orthogonal Parseval O R
    rw [transpose_submatrix,submatrix_mul_equiv,fromBlocks_transpose,fromBlocks_multiply]
    simp [show Qᵀ*Q=1 from hQ,show Hᵀ*H=1 from hH,fromBlocks_one]
  let v := fun i => (w i)⁻¹
  have hv (i) : 0<v i := inv_pos.mpr (hw _)
  let K := orientation v O
  have split : K⁻¹ = (fromBlocks (orientation d Q) 0 0 (orientation f H)).submatrix E.symm E.symm := by
    dsimp only [K]
    rw [inverse_orientation O hO v (fun i => (hv i).ne')]
    have he : diagonal w=(fromBlocks (diagonal d) 0 0 (diagonal f)).submatrix E.symm E.symm := by
      rw [fromBlocks_diagonal]
      ext i j
      obtain ⟨i,rfl⟩ := E.surjective i
      obtain ⟨j,rfl⟩ := E.surjective j
      cases i <;> cases j <;> simp [d,f,Matrix.submatrix_apply,diagonal_apply]
    simp only [v,inv_inv,orientation,O,he,transpose_submatrix,submatrix_mul_equiv,
      R,fromBlocks_transpose,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,transpose_zero]
  apply x_lower_of_orientation (by omega) v hv O hO
  intro I hI
  let J := Iᶜ
  by_cases hr : ∃ j : Fin a, E (.inr j) ∈ J
  · obtain ⟨j,hj⟩ := hr
    have hK := orientation_posDef v hv O hO
    have cost := reciprocal_diagonal_sum_le_residual K hK I
    have single := single_le_sum (s:=J) (f:= fun i => (K⁻¹ i i)⁻¹)
      (fun i _ => inv_nonneg.mpr (hK.inv.diag_pos (i:=i)).le) hj
    have diag : K⁻¹ (E (.inr j)) (E (.inr j))=avg := by
      rw [split]; simpa using hdiag j
    change (K⁻¹ (E (.inr j)) (E (.inr j)))⁻¹ ≤ ∑ i ∈ J, (K⁻¹ i i)⁻¹ at single
    rw [diag] at single
    change min L ((a:ℝ)/(∑ i, f i)) ≤ residual K I
    refine (min_le_right ..).trans (?_ : (a:ℝ)/(∑ i, f i) ≤ residual K I)
    simpa [avg] using single.trans cost
  · let B := J.preimage (fun i : Fin r => E (.inl i))
      ((E.injective.comp Sum.inl_injective).injOn)
    have onto (j : J) : ∃ i : Fin r, E (.inl i)=j.val := by
      obtain ⟨u,hu⟩ := E.surjective j.val
      cases u with
      | inl i => exact ⟨i,hu⟩
      | inr i => exact False.elim (hr ⟨i,hu ▸ j.property⟩)
    let proj (i : B) : J := ⟨E (.inl i.val),
      (Finset.mem_preimage (f:=fun i : Fin r => E (.inl i))).mp i.property⟩
    let G : B ≃ J := Equiv.ofBijective proj ⟨fun x y h => Subtype.ext
      ((E.injective.comp Sum.inl_injective) (congrArg Subtype.val h)),by
        intro j
        obtain ⟨i,hi⟩ := onto j
        exact ⟨⟨i,Finset.mem_preimage.mpr (hi ▸ j.property)⟩,Subtype.ext hi⟩⟩
    have hJ : J.card=2 := by
      dsimp [J]; rw [card_compl,Fintype.card_fin,hI]; omega
    have hB : B.card=2 := by simpa [hJ] using Fintype.card_congr G
    have eq : (principal K⁻¹ J).submatrix G G = principal (orientation d Q) B := by
      ext i j
      change K⁻¹ (E (.inl i.val)) (E (.inl j.val)) = _
      simp [split,principal,Matrix.submatrix_apply]
    have tr := G.sum_comp (fun j => (principal K⁻¹ J)⁻¹ j j)
    change (((principal K⁻¹ J)⁻¹).submatrix G G).trace = (principal K⁻¹ J)⁻¹.trace at tr
    rw [←Matrix.inv_submatrix_equiv,eq] at tr
    exact (min_le_left ..).trans ((hcore B hB).trans_eq tr)

end VolumePaper.PairEnd

