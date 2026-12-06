import VolumePaper.MultiEndHaarOmissionWitness
import VolumePaper.MultiEndHaarSharedRotation

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators ENNReal

theorem rotated_feature_resolvent {N r s : ℕ} (U : RMat N r) (O : RealOrthogonal r)
    (f : Fin s ↪ Fin N) (u : ℝ) :
    let X := sqrt (N:ℝ) • ((U*O.val).submatrix f id)
    (Xᵀ*X+u • (1 : Square r))⁻¹ =
      O.valᵀ*((N:ℝ) • featureGram U (univ.map f)+u • 1)⁻¹*O.val := by
  let R := U.submatrix f id
  let X := sqrt (N:ℝ) • ((U*O.val).submatrix f id)
  have row : (U*O.val).submatrix f id=R*O.val := rfl
  have factor : Xᵀ*X=O.valᵀ*((N:ℝ) • (Rᵀ*R))*O.val := by
    dsimp only [X]
    rw [row,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,←sq,sq_sqrt (Nat.cast_nonneg N)]
    simp only [transpose_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
  have ort : O.valᵀ*O.val=1 := O.property.1
  have rev : O.val*O.valᵀ=1 := O.property.2
  have one : O.valᵀ*(u • (1 : Square r))*O.val=u • 1 := by
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,ort]
  change (Xᵀ*X+_)⁻¹=_
  rw [factor,show featureGram U (univ.map f)=Rᵀ*R from (features_of_labels U f).symm,
    ←one,←Matrix.add_mul,←Matrix.mul_add,Matrix.mul_inv_rev,Matrix.mul_inv_rev,
    Matrix.inv_eq_right_inv rev,Matrix.inv_eq_right_inv ort]
  simp only [Matrix.mul_assoc,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,ort]

/-- One frame simultaneously protects the original anisotropic weights on
every admissible row subset. The entropy is paid once for the common
orientation, separately from the square Haar minor event. -/
theorem haar_weighted_omission_frame (N s L : ℕ) (lp : 0<L) (np : 0<N)
    (e : Fin (s+L) ↪ Fin N) (fit : s+L≤N) (w : Fin (s+L)→ℝ)
    {u H M δ : ℝ} (up : 0<u) (hp : 0<H) (mp : 0<M) (dp : 0<δ) (ds : δ<1)
    (wn : ∀i,0≤w i) (wc : ∀i,w i≤M) (mass : 0<∑i,w i)
    (rank : (L:ℝ)*u⁻¹≤(δ/2)*H)
    (raw : haarFrame N (s+L) e (someHaarMinor (q:=s+L) u H)<1)
    (entropy : (2:ℝ≥0∞)^N*(((s+L).choose L:ℝ≥0∞)*
      ENNReal.ofReal (exp (-(δ^2/(128*M))*((L:ℝ)*∑i,w i))))<ENNReal.ofReal (δ/4)) :
    ∃V : RMat N (s+L),Parseval V ∧ ∀(j : ℕ) (f : Fin j ↪ Fin N),j≤s+L →
      let X := sqrt (N:ℝ) • (V.submatrix f id)
      ((1-δ)*(∑i,w i)/(s+L:ℕ))*H < weightedGram w (Xᵀ*X+u • 1)⁻¹ := by
  classical
  let r := s+L
  obtain ⟨U,pu,protect⟩ := haar_omission_frame_of_square e fit up np raw
  let ι := {J : Finset (Fin N) // J.card≤r}
  let G (J : ι) := (N:ℝ) • featureGram U J.val
  let A (J : ι) := (G J+u • (1 : Square r))⁻¹
  have gp (J : ι) : (G J).PosSemidef := (feature_gram_pos U J.val).smul (Nat.cast_nonneg _)
  have ec (J : ι) := inverse_positive_ridge_eigen_cap (G J) (gp J) up
  let ps (J : ι) : (A J).PosSemidef := (ec J).choose
  have mc (J : ι) (i) : (ps J).isHermitian.eigenvalues i≤u⁻¹ := (ec J).choose_spec i
  have card : Fintype.card ι≤2^N := by
    have h := Fintype.card_le_of_injective (Subtype.val : ι→Finset (Fin N)) Subtype.val_injective
    simpa using h
  have budget := lt_of_le_of_lt (mul_le_mul_right' (show (Fintype.card ι:ℝ≥0∞)≤(2:ℝ≥0∞)^N by exact_mod_cast card) _) entropy
  obtain ⟨O,rot⟩ := shared_anisotropic_rotation s L lp w A ps (inv_pos.mpr up) mp dp ds wn wc mc mass
    (fun J=>rank.trans (mul_le_mul_of_nonneg_left (protect J.val J.property).le (by positivity))) budget
  refine ⟨U*O.val,?_,?_⟩
  · change (U*O.val)ᵀ*(U*O.val)=1
    rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc Uᵀ U,show Uᵀ*U=1 from pu,Matrix.one_mul]
    exact O.property.1
  intro j f jr
  let J : ι := ⟨univ.map f,by simpa using jr⟩
  dsimp only
  rw [rotated_feature_resolvent U O f u]
  have coeff : 0≤(1-δ)*(∑i,w i)/(r:ℝ) := div_nonneg (mul_nonneg (sub_pos.mpr ds).le mass.le) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left (protect J.val J.property).le coeff).trans_lt (rot J)

#print axioms haar_weighted_omission_frame
end VolumePaper.MultiEnd
