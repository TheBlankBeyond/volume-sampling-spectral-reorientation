import VolumePaper.MatchedComplement

namespace VolumePaper.Model
open Matrix Finset

theorem complement_residual_general {n d : ℕ} (hd : 0 < d) (e : Fin d ↪ Fin n) (O : Square n)
    (hO : Orthogonal O) {t : ℝ} (ht : 0 < t) (I : Finset (Fin n)) (hI : I.card = d) :
    residual (orientation (complementSpectrum e t) O) I =
    ((n:ℝ)-2*d)/(1+t) + ridgeCost (O.submatrix id e) I t := by
  classical
  let U := O.submatrix id e
  let X := rows U Iᶜ
  let Y := rows U I
  have hsplit : Y.transpose * Y + X.transpose * X = 1 :=
    rows_compl_sum U (compressed_orthogonal_parseval e O hO) I
  have hshift : (1+t) • (1 : Square d) - X.transpose * X = t • 1 + Y.transpose * Y := by
    rw [add_smul, one_smul]
    conv_lhs => lhs; lhs; rw [← hsplit]
    abel
  have hps : (Y.transpose * Y).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self Y
  have hp : (t • (1 : Square d) + Y.transpose * Y).PosDef := (Matrix.PosDef.one.smul ht).add_posSemidef hps
  have hp' : principal ((1+t) • (1 : Square n) - U * U.transpose) Iᶜ =
      (1+t) • (1 : Matrix ↥(Iᶜ : Finset (Fin n)) ↥(Iᶜ : Finset (Fin n)) ℝ) - X * X.transpose := by
    ext i j
    change (1+t) * (1 : Square n) i.val j.val - _ = (1+t) * (1 : Matrix ↥(Iᶜ : Finset (Fin n)) ↥(Iᶜ : Finset (Fin n)) ℝ) i j - _
    congr 2
    simp only [Matrix.one_apply, Subtype.coe_inj]
  rw [residual, complement_inverse e O hO ht, hp',
    rectangular_complement_trace X (1+t) (by linarith) (by rw [hshift]; exact isUnit_iff_ne_zero.mpr hp.det_pos.ne'),
    hshift]
  have hsmall : (t • (1 : Square d) + Y.transpose * Y)⁻¹.trace = ridgeCost U I t :=
    Ridge.column_ridge_trace U I hI hd ht
  rw [hsmall]
  have hn : d ≤ n := hI ▸ (by simpa using I.card_le_univ : I.card ≤ n)
  congr 2
  simp only [Fintype.card_coe, card_compl, Fintype.card_fin, hI, Nat.cast_sub hn, Nat.cast_ofNat]
  ring


/-- The physical maximization uses the same Parseval frames in both games. -/
theorem complement_orientation_minimum_general {n d : ℕ} (hd : 0 < d) (e : Fin d ↪ Fin n) (O : Square n)
    (hO : Orthogonal O) {t : ℝ} (ht : 0 < t) :
    sInf {r | ∃ I : Finset (Fin n), I.card = d ∧ r = residual (orientation (complementSpectrum e t) O) I} =
    ((n:ℝ)-2*d)/(1+t) + ridgeMinimum (O.submatrix id e) t := by
  let U := O.submatrix id e
  let c := ((n:ℝ)-2*d)/(1+t)
  let s := {r | ∃ I : Finset (Fin n), I.card = d ∧ r = ridgeCost U I t}
  obtain ⟨I,hI,_⟩ := ProjectorLimit.parseval_hasBasis U (compressed_orthogonal_parseval e O hO)
  have hne : s.Nonempty := ⟨_,I,hI,rfl⟩
  have hfin : s.Finite := (Set.finite_range (fun I : Finset (Fin n) => ridgeCost U I t)).subset
    (by rintro r ⟨J,_,rfl⟩; exact ⟨J,rfl⟩)
  have heq : {r | ∃ I : Finset (Fin n), I.card = d ∧ r = residual (orientation (complementSpectrum e t) O) I} =
      (OrderIso.addLeft c) '' s := by
    ext r
    constructor
    · rintro ⟨J,hJ,rfl⟩
      exact ⟨_,⟨J,hJ,rfl⟩,(complement_residual_general hd e O hO ht J hJ).symm⟩
    · rintro ⟨_,⟨J,hJ,rfl⟩,rfl⟩
      exact ⟨J,hJ,(complement_residual_general hd e O hO ht J hJ).symm⟩
  rw [heq, ← (OrderIso.addLeft c).map_csInf' hne hfin.bddBelow]
  rfl

theorem complement_numerator_general {n d : ℕ} (hd : 0 < d) (e : Fin d ↪ Fin n) (hn : 2*d ≤ n) {t : ℝ} (ht : 0 < t) :
    x (complementSpectrum e t) d = ((n:ℝ)-2*d)/(1+t) + ridgeMaximum n d t := by
  let c := ((n:ℝ)-2*d)/(1+t)
  let s := {r | ∃ U : RMat n d, Parseval U ∧ r = ridgeMinimum U t}
  obtain ⟨V,hV⟩ := ProjectorLimit.exists_parseval (n := n) (d := d) (by omega)
  have hne : s.Nonempty := ⟨_,V,hV,rfl⟩
  have hb : BddAbove s := by
    refine ⟨(d:ℝ)*((n:ℝ)-d+1), ?_⟩
    rintro _ ⟨U,hU,rfl⟩
    apply le_trans _ (Ridge.basisCost_upper U hU hd (by omega))
    have hh := ProjectorLimit.ridgeMinimum_le (ProjectorLimit.parseval_hasBasis U hU) ht
    simpa [ridgeMinimum, ProjectorLimit.ridgeMinimum, ProjectorLimit.costSet, ridgeCost,
      ProjectorLimit.ridgeCost] using hh
  unfold x
  have heq : {r | ∃ O : Square n, Orthogonal O ∧ r =
      sInf {v | ∃ I : Finset (Fin n), I.card = d ∧ v = residual (orientation (complementSpectrum e t) O) I}} =
      (OrderIso.addLeft c) '' s := by
    ext r
    constructor
    · rintro ⟨O,hO,rfl⟩
      exact ⟨_,⟨O.submatrix id e,compressed_orthogonal_parseval e O hO,rfl⟩,
        (complement_orientation_minimum_general hd e O hO ht).symm⟩
    · rintro ⟨_,⟨U,hU,rfl⟩,rfl⟩
      obtain ⟨O,hO,ho⟩ := extend_parseval e U hU
      have hOU : O.submatrix id e = U := by ext i j; exact ho i j
      refine ⟨O,hO,?_⟩
      rw [complement_orientation_minimum_general hd e O hO ht, hOU]
      rfl
  rw [heq, ← (OrderIso.addLeft c).map_csSup' hne hb]
  rfl

end VolumePaper.Model
