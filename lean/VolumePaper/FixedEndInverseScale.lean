import VolumePaper.FixedEndInverseUpper
import VolumePaper.FixedEndTrialScale

namespace VolumePaper.FixedEnd
open Finset Matrix VolumePaper.Model VolumePaper.Design
noncomputable section

theorem inverse_game_order_of_scores {k r : ℕ} (s t c : ℝ) (hs : 0<s) (ht : 0<t) (hc : 0<c)
    (B C : Square r) (ord : ∀ X : RMat k r,inverseRidge s B X≤c*inverseRidge t C X) :
    inverseGame k s B≤c*inverseGame k t C := by
  by_contra! h
  let b := (inverseGame k s B+c*inverseGame k t C)/2
  have step' : (b:EReal)<supportGame (fun X : RMat k r => (inverseRidge s B X:EReal)) Set.univ := by
    rw [←inverse_game_real s hs]
    exact EReal.coe_lt_coe_iff.mpr (by dsimp [b]; linarith)
  obtain ⟨_,⟨m',p',W',_,hp',rfl⟩,lt'⟩ := lt_sSup_iff.mp step'
  have good : inverseGame k t C<b/c := by
    apply (lt_div_iff₀ hc).mpr
    dsimp [b]
    linarith only [h,mul_comm c (inverseGame k t C)]
  obtain ⟨f,hf⟩ := inverse_game_word t ht C p' W' hp' (b/c) good
  have low : b < inverseRidge s B (W'.submatrix f id) :=
    EReal.coe_lt_coe_iff.mp (lt'.trans_le (iInf_le _ f))
  have hi := mul_lt_mul_of_pos_left hf hc
  rw [show c*(b/c)=b by field_simp] at hi
  exact (not_lt_of_ge ((ord _).trans hi.le)) low

theorem inverse_ridge_scale {r k : ℕ} (s : ℝ) (hs : 0<s) (B : Square r) (X : RMat k r) :
    inverseRidge s (Real.sqrt s • B) X=s⁻¹*inverseRidge 1 B X := by
  let Y := X*B
  have eq : (X*(Real.sqrt s • B))*(X*(Real.sqrt s • B))ᵀ=s • (Y*Yᵀ) := by
    rw [Matrix.mul_smul,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    have e := Real.sq_sqrt hs.le
    rw [pow_two] at e
    rw [e]
  have pd : ((1 : Square k)+Y*Yᵀ).PosDef := Matrix.PosDef.one.add_posSemidef
    (Matrix.posSemidef_self_mul_conjTranspose Y)
  rw [inverseRidge,inverseRidge,eq,←smul_add,inv_smul_real _ hs.ne' pd.det_pos.ne',trace_smul,smul_eq_mul]
  simp [Y]

theorem inverse_game_scale {r k : ℕ} (s : ℝ) (hs : 0<s) (B : Square r) :
    inverseGame k s (Real.sqrt s • B)=s⁻¹*inverseGame k 1 B := by
  apply le_antisymm
  · exact inverse_game_order_of_scores s 1 _ hs one_pos (inv_pos.mpr hs) _ _
      (fun X => (inverse_ridge_scale s hs B X).le)
  · have h := inverse_game_order_of_scores (k:=k) 1 s s one_pos hs hs B (Real.sqrt s • B) (fun X => by
      rw [inverse_ridge_scale s hs B X,←mul_assoc,mul_inv_cancel₀ hs.ne',one_mul])
    have z := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hs.le)
    rwa [←mul_assoc,inv_mul_cancel₀ hs.ne',one_mul] at z

theorem inverse_trial_scale {r l : ℕ} (a : Fin r→ℝ) (ha : ∀ j,0<a j)
    (s : ℝ) (hs : 0<s) (hl : 0<l) :
    inverseTrialAt a s l=inverseTrialAt (fun j => a j/s) 1 l := by
  let a' j := a j/s
  have b : diagonal (fun j => Real.sqrt (a j))=
      Real.sqrt s • diagonal (fun j => Real.sqrt (a' j)) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp only [diagonal_apply_eq,smul_apply,smul_eq_mul]
      rw [←Real.sqrt_mul hs.le]
      congr 1
      dsimp [a']
      field_simp [hs.ne']
    · simp [h,diagonal_apply]
  have d (j) : trialCoefficientAt a s j=s^j*trialCoefficientAt a' 1 j := by
    rw [trial_coefficient_scale a s hs,trial_coefficient_scale a' 1 one_pos,one_pow,one_mul]
    simp [a']
  rw [inverseTrialAt,inverseTrialAt,b,inverse_game_scale s hs,d l,d (l-1)]
  have nz (j : ℕ) : trialCoefficientAt a' 1 j≠0 :=
    (trial_coefficient_positive a' (fun i => div_pos (ha i) hs) 1 one_pos _).ne'
  have power : s^l=s^(l-1)*s := by rw [←pow_succ]; congr; omega
  rw [power]
  change s⁻¹*inverseGame l 1 (diagonal (fun j => Real.sqrt (a' j)))*
    (s^(l-1)*s*trialCoefficientAt a' 1 l)/(s^(l-1)*trialCoefficientAt a' 1 (l-1)) =
    inverseGame l 1 (diagonal (fun j => Real.sqrt (a' j)))*
      trialCoefficientAt a' 1 l/trialCoefficientAt a' 1 (l-1)
  field_simp [hs.ne',nz]

#print axioms inverse_trial_scale
end
end VolumePaper.FixedEnd
