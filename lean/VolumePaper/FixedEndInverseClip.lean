import VolumePaper.FixedEndInverseAnchor
import VolumePaper.FixedEndPatternLimit

namespace VolumePaper.FixedEnd
open Matrix Finset Set Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology Classical
noncomputable section

/-- For tilted physical samples, repetitions occur only on sufficiently
heavy labels. Their complete integer multiplicity is absorbed by the
original unattenuated information in a single observation. -/
theorem clipped_inverse_words {r k : ℕ} (n : ℕ → ℕ) (hn : ∀ i, 0<n i)
    (hgrows : Tendsto n atTop atTop) (U : ∀ i, RMat (n i) r) (hU : ∀ i, Parseval (U i))
    (ε : ℝ) (he : 0<ε) (F : RMat k r → ℝ) (hF : Continuous F) (C : ℝ)
    (hdesign : ∀ (m : ℕ) (w : Fin m → ℝ) (W : RMat m r), Isotropic w W →
      ∃ f : Fin k → Fin m, F (W.submatrix f id)<C) :
    let t (i : ℕ) (j : Fin (n i)) := ((n i):ℝ)⁻¹+ε*∑ a, (U i j a)^2
    let c := 1+(r:ℝ)*ε
    let Z (i : ℕ) : RMat (n i) r := fun j a => Real.sqrt c/Real.sqrt (t i j)*U i j a
    ∀ᶠ i in atTop, ∃ f : Fin k → Fin (n i),
      (∀ j, (wordCount f j:ℝ)≤(n i:ℝ)*t i j) ∧ F ((Z i).submatrix f id)<C := by
  let t (i : ℕ) (j : Fin (n i)) := ((n i):ℝ)⁻¹+ε*∑ a, (U i j a)^2
  let c := 1+(r:ℝ)*ε
  let Z (i : ℕ) : RMat (n i) r := fun j a => Real.sqrt c/Real.sqrt (t i j)*U i j a
  let p (i : ℕ) (j : Fin (n i)) := t i j/c
  have N (i) : 0<(n i:ℝ) := by exact_mod_cast hn i
  have ht (i j) : ((n i):ℝ)⁻¹≤t i j := le_add_of_nonneg_right (mul_nonneg he.le
    (sum_nonneg (fun a _ => sq_nonneg _)))
  have pt i j : 0<t i j := (inv_pos.mpr (N i)).trans_le (ht i j)
  have hc : 0<c := by dsimp [c]; positivity
  have iso (i) : Isotropic (p i) (Z i) ∧ ∀ j, ∑ a, (Z i j a)^2≤c/ε := by
    let T : Square (n i) := diagonal (fun _ => ((n i):ℝ)⁻¹)
    have htr : T.trace=1 := by simp [T,Matrix.trace_diagonal,(N i).ne']
    have H := normalized_row_law (U i) (hU i) T htr
      (fun j => by simp [T]) he (fun j => by simpa [T,t] using pt i j)
    simpa only [T,diagonal_apply_eq] using H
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
  let g (i) (a b : Fin (n i)) : ℝ := if b=a then
    (if (n i:ℝ)*t i a<k then 1 else 0) else 0
  have hg i a b : 0≤g i a b := by dsimp [g]; split_ifs <;> norm_num
  have g0 : Tendsto (fun i => ∑ a, ∑ b, p i a*p i b*g i a b) atTop (𝓝 0) := by
    apply squeeze_zero (g := fun i => (k:ℝ)/c/(n i:ℝ))
    · intro i
      exact sum_nonneg (fun a _ => sum_nonneg (fun b _ => mul_nonneg
        (mul_pos ((iso i).1.positive a) ((iso i).1.positive b)).le (hg i a b)))
    · intro i
      have eq (a : Fin (n i)) : (∑ b, p i a*p i b*g i a b)=
          p i a*p i a*(if (n i:ℝ)*t i a<k then 1 else 0) := by
        simp [g,mul_ite]
      rw [show (k:ℝ)/c/(n i:ℝ)=(k:ℝ)/c/(n i:ℝ)*(∑ a,p i a) by rw [(iso i).1.mass,mul_one],
        Finset.mul_sum]
      apply sum_le_sum
      intro a _
      rw [eq]
      split_ifs with ha
      · rw [mul_one]
        apply mul_le_mul_of_nonneg_right _ ((iso i).1.positive a).le
        dsimp only [p]
        apply (le_div_iff₀ (N i)).mpr
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (by simpa [mul_comm] using ha.le) hc.le
      · simpa using mul_nonneg (div_nonneg (div_nonneg (Nat.cast_nonneg _) hc.le) (N i).le)
          ((iso i).1.positive a).le
    · exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hgrows)
  have good := limiting_continuous_word V hv n p z (fun i => (iso i).1) g hg g0 F hF C hdesign
  filter_upwards [good] with i hi
  obtain ⟨f,hpair,hscore⟩ := hi
  refine ⟨f,fun j => ?_,hscore⟩
  by_cases hlow : (n i:ℝ)*t i j<k
  · have hcount : wordCount f j≤1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      by_contra hne
      have q := hpair a b hne
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      simpa [g,ha',hb',hlow] using q
    have hh := mul_le_mul_of_nonneg_left (ht i j) (N i).le
    rw [mul_inv_cancel₀ (N i).ne'] at hh
    exact (show (wordCount f j:ℝ)≤1 by exact_mod_cast hcount).trans hh
  · have hcount : wordCount f j≤k := by
      simpa [wordCount] using (card_filter_le (s := (univ : Finset (Fin k))) (p := fun a => f a=j))
    exact (show (wordCount f j:ℝ)≤k by exact_mod_cast hcount).trans (le_of_not_gt hlow)

end
end VolumePaper.FixedEnd

