import VolumePaper.FixedEndWordLimit
import VolumePaper.FixedEndNoise

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design VolumePaper.PairTail
open scoped BigOperators Topology Classical
noncomputable section

/-- Diagonal physical row-noise precision in the coordinates of the normalized law. -/
theorem normalized_row_precision {n r k : ℕ} (U : RMat n r) (f : Fin k → Fin n)
    (t : Fin n → ℝ) (ht : ∀ i, 0<t i) (c b : ℝ) (hc : 0<c) (hb : 0<b) :
    let Z : RMat k r := fun i j => Real.sqrt c/Real.sqrt (t (f i))*U (f i) j
    (U.submatrix f id)ᵀ*(diagonal (fun i => b*t (f i)))⁻¹*U.submatrix f id =
      (b*c)⁻¹ • (Zᵀ*Z) := by
  dsimp only
  ext j l
  have diag_inv : (diagonal (fun i => b*t (f i)))⁻¹=diagonal (fun i => (b*t (f i))⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    rw [← diagonal_one]
    apply congrArg diagonal
    funext i
    exact mul_inv_cancel₀ (mul_pos hb (ht (f i))).ne'
  rw [diag_inv, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,submatrix_apply,id_eq]
  apply sum_congr rfl
  intro i _
  have hs : (Real.sqrt (t (f i)))^2=t (f i) := Real.sq_sqrt (ht _).le
  have hc' : (Real.sqrt c)^2=c := Real.sq_sqrt hc.le
  field_simp [hc.ne',hb.ne',(ht _).ne',(Real.sqrt_pos.mpr (ht _)).ne']
  ring_nf at hs hc' ⊢
  nlinarith only [congrArg (fun x : ℝ => x*(U (f i) j*U (f i) l)*(t (f i))) hc',
    congrArg (fun x : ℝ => x*(U (f i) j*U (f i) l)*c) hs]

/-- For arbitrary fixed rank, the normalized physical decomposition with
diffuse spectral tail supplies an exact-size physical selection below every
strict finite-law threshold for the scaled design. -/
theorem normalized_physical_upper {r k : ℕ}
    (n : ℕ → ℕ) (hk : ∀ i, k≤n i)
    (K T : (i : ℕ) → Square (n i)) (U : (i : ℕ) → RMat (n i) r)
    (A : ℕ → Square r) (hK : ∀ i, (K i).PosDef) (hA : ∀ i, (A i).PosDef)
    (hdec : ∀ i, K i=U i*A i*(U i)ᵀ+T i) (hU : ∀ i, Parseval (U i))
    (hTs : ∀ i, (T i)ᵀ=T i) (hTU : ∀ i, T i*U i=0)
    (htr : ∀ i, (T i).trace=1) (hdiag : ∀ i j, 0≤T i j j)
    (O : (i : ℕ) → Square (n i)) (ho : ∀ i, Orthogonal (O i))
    (w : (i : ℕ) → Fin (n i) → ℝ) (hw : ∀ i j, 0≤w i j) (hm : ∀ i, ∑ j, w i j=1)
    (bound : ℕ → ℝ) (hwB : ∀ i j, w i j≤bound i) (hB : Tendsto bound atTop (𝓝 0))
    (hTw : ∀ i, T i=orientation (w i) (O i))
    (D : Square r) (hd : Tendsto (fun i => (A i)⁻¹) atTop (𝓝 D))
    (ε δ C : ℝ) (he : 0<ε) (hδ : 0<δ)
    (ht : ∀ i j, 0<T i j j+ε*∑ l, (U i j l)^2)
    (hdesign : ∀ (m : ℕ) (p : Fin m → ℝ) (W : RMat m r), Isotropic p W →
      ∃ f : Fin k → Fin m, let X := W.submatrix f id
        let M := D+((1+(k:ℝ)*δ)*(1+(r:ℝ)*ε))⁻¹ • (Xᵀ*X)
        M.det≠0 ∧ M⁻¹.trace<C) :
    ∀ᶠ i in atTop, ∃ I : Finset (Fin (n i)), I.card=k ∧ residual (K i) I<1+C := by
  let t (i) (j : Fin (n i)) := T i j j+ε*∑ l, (U i j l)^2
  let c := 1+(r:ℝ)*ε
  let b := 1+(k:ℝ)*δ
  let p (i) (j : Fin (n i)) := t i j/c
  let Z (i) : RMat (n i) r := fun j l => Real.sqrt c/Real.sqrt (t i j)*U i j l
  have hc : 0<c := by dsimp [c]; positivity
  have hb : 0<b := by dsimp [b]; positivity
  have iso (i) : Isotropic (p i) (Z i) ∧ ∀ j, ∑ l, (Z i j l)^2≤c/ε :=
    normalized_row_law (U i) (hU i) (T i) (htr i) (hdiag i) he (ht i)
  let R := Real.sqrt (c/ε)
  let Ω := Fin r → Set.Icc (-R) R
  let V (z : Ω) (j : Fin r) := (z j).val
  have hv : Continuous V := by unfold V; fun_prop
  have coord (i) (j : Fin (n i)) (l) : Z i j l ∈ Set.Icc (-R) R := by
    have hh := (Finset.single_le_sum (f := fun l => (Z i j l)^2)
      (fun l _ => sq_nonneg _) (Finset.mem_univ l)).trans ((iso i).2 j)
    exact ⟨neg_le.mp (Real.le_sqrt_of_sq_le (by simpa only [neg_sq] using hh : (-Z i j l)^2≤c/ε)),
      Real.le_sqrt_of_sq_le hh⟩
  let z (i) (j : Fin (n i)) : Ω := fun l => ⟨Z i j l,coord i j l⟩
  let g (i) (a b : Fin (n i)) := (T i a b)^2/(t i a*t i b)
  have hg i a b : 0≤g i a b := div_nonneg (sq_nonneg _) (mul_pos (ht i a) (ht i b)).le
  have g0 : Tendsto (fun i => ∑ a, ∑ b, p i a*p i b*g i a b) atTop (𝓝 0) := by
    apply squeeze_zero
    · intro i
      exact sum_nonneg (fun a _ => sum_nonneg (fun b _ => mul_nonneg
        (mul_pos ((iso i).1.positive a) ((iso i).1.positive b)).le (hg i a b)))
    · intro i
      have h := normalized_noise_second_moment (O i) (ho i) (w i) (hw i) (hm i) (bound i)
        (hwB i) (t i) (ht i) hc
      simpa only [← hTw i] using h
    · simpa using hB.div_const (c^2)
  have good := limiting_quiet_design_word (k := k) V hv n p z (fun i => (iso i).1) g hg g0 D
    (fun i => (A i)⁻¹) hd (b*c)⁻¹ C (δ^2) (sq_pos_of_pos hδ) hdesign
  filter_upwards [good] with i hi
  obtain ⟨f,hn,hscore⟩ := hi
  obtain ⟨I,hI,_,hR⟩ := physical_quiet_word (hk i) (hK i) (U i) (A i) (hA i) (hdec i)
    (hU i) (hTs i) (hTU i) (t i) (ht i) (fun j => le_add_of_nonneg_right (mul_nonneg he.le
      (sum_nonneg (fun l _ => sq_nonneg _)))) f hδ hn
  refine ⟨I,hI,hR.trans_lt ?_⟩
  rw [htr i, normalized_row_precision (U i) f (t i) (ht i) c b hc hb]
  exact add_lt_add_right hscore 1

end
end VolumePaper.FixedEnd
