import VolumePaper.FixedEndInverseRidge
import VolumePaper.FrameExtension
import VolumePaper.FixedEndInverseTrial

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design VolumePaper.PairTail
noncomputable section

def inverseFlatSpectrum {r : ℕ} (a : Fin r → ℝ) (b : ℕ) (s : ℝ) : Fin (r+b) → ℝ :=
  Fin.addCases a (fun _ : Fin b => s/(b:ℝ))

theorem inverse_flat_noise_decomposition {r b : ℕ} (a : Fin r → ℝ) (s : ℝ)
    (O : Square (r+b)) (hO : Orthogonal O) :
    let σ := s/(b:ℝ)
    let U : RMat (r+b) r := O.submatrix id (Fin.castAdd b)
    orientation (inverseFlatSpectrum a b s) O =
      σ • (1 : Square (r+b))+U*diagonal (fun j => a j-σ)*Uᵀ := by
  let σ := s/(b:ℝ)
  let U : RMat (r+b) r := O.submatrix id (Fin.castAdd b)
  let w : Fin (r+b) → ℝ := Fin.addCases (fun j => a j-σ) (fun _ => 0)
  have diag : diagonal (inverseFlatSpectrum a b s)=σ • (1 : Square (r+b))+diagonal w := by
    ext i j
    by_cases h : i=j
    · subst j
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp [inverseFlatSpectrum,w]
      · simp [inverseFlatSpectrum,w,σ,Matrix.one_apply]
    · simp [h,Matrix.one_apply]
  have head : orientation w O=U*diagonal (fun j => a j-σ)*Uᵀ := by
    ext i j
    rw [pairtail_orient_entry,Fin.sum_univ_add,Matrix.mul_apply]
    simp [w,U,Matrix.mul_diagonal]
  rw [orientation,diag,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,show O*Oᵀ=1 from Matrix.mul_eq_one_comm.mp hO]
  exact congrArg (fun T => σ • (1 : Square (r+b))+T) head

/-- The rescaled physical inverse compression is uniformly close in
Loewner order to the virtual ridge, without a bound on the sampled rows. -/
theorem inverse_flat_ridge_sandwich {r b l : ℕ} (hb : 0<b)
    (a : Fin r → ℝ) (ha : ∀ j,0<a j) (s : ℝ) (hs : 0<s)
    (ε : ℝ) (hε : 0≤ε) (hε1 : ε<1)
    (hd : ∀ j,s/(b:ℝ)≤ε*a j) (hn : (r+b:ℕ)*(s/(b:ℝ))≤(1+ε)*s)
    (O : Square (r+b)) (hO : Orthogonal O) (f : Fin l ↪ Fin (r+b)) :
    let V : RMat (r+b) r := Real.sqrt ((r+b:ℕ):ℝ) • O.submatrix id (Fin.castAdd b)
    let score := inverseRidge s (diagonal (fun j => Real.sqrt (a j))) (V.submatrix f id)
    let Q := (orientation (inverseFlatSpectrum a b s) O).submatrix f f
    score/(1+ε) ≤ Q⁻¹.trace/((r+b:ℕ):ℝ) ∧
      Q⁻¹.trace/((r+b:ℕ):ℝ) ≤ score/(1-ε) := by
  let σ := s/(b:ℝ)
  let U : RMat (r+b) r := O.submatrix id (Fin.castAdd b)
  let N : ℝ := ((r+b:ℕ):ℝ)
  let V : RMat (r+b) r := Real.sqrt N • U
  let X : RMat l r := V.submatrix f id
  let D := diagonal a
  let Q := (orientation (inverseFlatSpectrum a b s) O).submatrix f f
  let G := N • Q
  let H := s • (1 : Square l)+X*D*Xᵀ
  have bn : 0<(b:ℝ) := by exact_mod_cast hb
  have Np : 0<N := by dsimp only [N]; exact_mod_cast (by omega : 0<r+b)
  have σp : 0<σ := div_pos hs bn
  have lowN : s≤N*σ := by
    change s≤(N*(s/(b:ℝ)))
    rw [←mul_div_assoc]
    apply (le_div_iff₀ bn).mpr
    have z : (b:ℝ)≤N := by dsimp only [N]; exact_mod_cast (Nat.le_add_left b r)
    nlinarith only [mul_le_mul_of_nonneg_right z hs.le]
  have q : G = (N*σ) • (1 : Square l)+X*diagonal (fun j => a j-σ)*Xᵀ := by
    have e : Q=σ • (1 : Square l)+(U.submatrix f id)*
        diagonal (fun j => a j-σ)*(U.submatrix f id)ᵀ := by
      unfold Q
      rw [inverse_flat_noise_decomposition a s O hO]
      ext i j
      simp [Matrix.one_apply,f.injective.eq_iff,Matrix.mul_apply,σ,U]
    rw [show G=N • Q from rfl,e,smul_add,smul_smul]
    congr 1
    have x : X=Real.sqrt N • U.submatrix f id := rfl
    rw [x,transpose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Real.mul_self_sqrt Np.le]
  have posw (j : Fin (r+b)) : 0 < inverseFlatSpectrum a b s j :=
    Fin.addCases (fun i => by simpa [inverseFlatSpectrum] using ha i)
      (fun i => by simpa [inverseFlatSpectrum,σ] using σp) j
  have Qp : Q.PosDef := (orientation_posDef _ posw O hO).submatrix f.injective
  have Gp : G.PosDef := Qp.smul Np
  have Hp : H.PosDef := (Matrix.PosDef.one.smul hs).add_posSemidef
    ((posSemidef_diagonal_iff.mpr (fun j => (ha j).le)).mul_mul_conjTranspose_same X)
  have hsL : 0<1-ε := sub_pos.mpr hε1
  have hsU : 0<1+ε := by linarith
  have lo : (G-(1-ε) • H).PosSemidef := by
    have le : 0≤N*σ-(1-ε)*s := by linarith only [lowN,mul_nonneg hε hs.le]
    have tail : (diagonal (fun j => a j-σ)-(1-ε) • D).PosSemidef := by
      rw [show diagonal (fun j => a j-σ)-(1-ε) • D=diagonal (fun j => ε*a j-σ) by
        ext i j
        by_cases eq : i=j <;> simp [D,eq] <;> ring]
      exact posSemidef_diagonal_iff.mpr (fun j => sub_nonneg.mpr (hd j))
    have z := (Matrix.PosDef.one.posSemidef.smul le).add (tail.mul_mul_conjTranspose_same X)
    convert z using 1
    simp only [q,H,conjTranspose_eq_transpose_of_trivial,smul_add,smul_smul,Matrix.mul_sub,
      Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,sub_smul]
    abel
  have hi : ((1+ε) • H-G).PosSemidef := by
    have le : 0≤(1+ε)*s-N*σ := sub_nonneg.mpr hn
    have tail : ((1+ε) • D-diagonal (fun j => a j-σ)).PosSemidef := by
      rw [show (1+ε) • D-diagonal (fun j => a j-σ)=diagonal (fun j => ε*a j+σ) by
        ext i j
        by_cases eq : i=j <;> simp [D,eq] <;> ring]
      exact posSemidef_diagonal_iff.mpr (fun j => add_nonneg (mul_nonneg hε (ha j).le) σp.le)
    have z := (Matrix.PosDef.one.posSemidef.smul le).add (tail.mul_mul_conjTranspose_same X)
    convert z using 1
    simp only [q,H,conjTranspose_eq_transpose_of_trivial,smul_add,smul_smul,Matrix.mul_sub,
      Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,sub_smul]
    abel
  have bB : let B := diagonal (fun j => Real.sqrt (a j)); (X*B)*(X*B)ᵀ=X*D*Xᵀ := by
    dsimp only
    rw [transpose_mul,diagonal_transpose,Matrix.mul_assoc X (diagonal _),
      ←Matrix.mul_assoc (diagonal _) (diagonal _),diagonal_mul_diagonal]
    simp_rw [Real.mul_self_sqrt (ha _).le]
    rw [Matrix.mul_assoc]
  have score : inverseRidge s (diagonal (fun j => Real.sqrt (a j))) X=H⁻¹.trace := by
    unfold inverseRidge
    rw [bB]
  have sc {i : ℕ} (Y : Square i) (hY : Y.PosDef) {t : ℝ} (ht : 0<t) :
      (t • Y)⁻¹.trace=Y⁻¹.trace/t := by
    rw [inv_smul_real Y ht.ne' hY.det_pos.ne',trace_smul,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have Lu := PairEnd.trace_inv_antitone G ((1-ε) • H) Gp (Hp.smul hsL) lo
  have Ul := PairEnd.trace_inv_antitone ((1+ε) • H) G (Hp.smul hsU) Gp hi
  rw [show G=N • Q from rfl,sc Q Qp Np,sc H Hp hsL] at Lu
  rw [show G=N • Q from rfl,sc Q Qp Np,sc H Hp hsU] at Ul
  change inverseRidge s (diagonal (fun j => Real.sqrt (a j))) X/(1+ε) ≤ Q⁻¹.trace/N ∧
    Q⁻¹.trace/N ≤ inverseRidge s (diagonal (fun j => Real.sqrt (a j))) X/(1-ε)
  rw [score]
  exact ⟨Ul,Lu⟩

#print axioms inverse_flat_ridge_sandwich

end
end VolumePaper.FixedEnd
