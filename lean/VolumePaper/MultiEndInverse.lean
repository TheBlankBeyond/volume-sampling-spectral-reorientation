import VolumePaper.UniversalHarmonic

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- Replicating each row on a group of any positive population, at its
inverse square-root loading, preserves the physical Parseval identity. -/
theorem population_lift {n N s : ℕ} (q : Fin N → ℕ) (hq : ∀ i, 0<q i)
    (e : (Σ i : Fin N, Fin (q i)) ≃ Fin n)
    (V : RMat N s) (hV : Parseval V) :
    Parseval (fun i j => V (e.symm i).1 j / Real.sqrt (q (e.symm i).1) : RMat n s) := by
  classical
  ext j k
  have h := congrArg (fun M : Square s => M j k) hV
  change (∑ u, V u j * V u k) = _ at h
  change (∑ i, V (e.symm i).1 j / Real.sqrt (q (e.symm i).1) *
    (V (e.symm i).1 k / Real.sqrt (q (e.symm i).1))) = _
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_sigma]
  convert h using 1
  apply sum_congr rfl
  intro u _
  have hq' : (0 : ℝ)<q u := by exact_mod_cast hq u
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt hq'.le]
  field_simp

/-- The frame on strong inverse axes produces an actual orientation of the
given positive spectrum. Its inverse covariance is dominated, in positive
semidefinite order, by a flat weak background and the strong frame Gram. -/
theorem orient_inverse_with_frame {s k : ℕ} (v : Fin (s+k) → ℝ) (hv : ∀ i,0<v i)
    (U : RMat (s+k) s) (hU : Parseval U) {w c : ℝ} (hc : 0≤c)
    (hstrong : ∀ j : Fin s, (v (j.castAdd k))⁻¹ ≤ w)
    (hweak : ∀ j : Fin k, (v (j.natAdd s))⁻¹ ≤ c) :
    ∃ O : Square (s+k), Orthogonal O ∧ (∀ i j, O i (j.castAdd k) = U i j) ∧
      (c • (1 : Square (s+k)) + w • (U*Uᵀ) - (orientation v O)⁻¹).PosSemidef := by
  classical
  let incl : Fin s ↪ Fin (s+k) :=
    ⟨fun j => j.castAdd k, fun i j h => Fin.ext (congrArg (fun z : Fin (s+k) => z.val) h)⟩
  obtain ⟨O,hO,hcols⟩ := extend_parseval incl U hU
  have col (i : Fin (s+k)) (j : Fin s) : O i (j.castAdd k) = U i j := hcols i j
  let strong : Fin (s+k) → ℝ := Fin.addCases (fun _ => w) (fun _ => 0)
  have he : ∀ j, 0 ≤ c+strong j-(v j)⁻¹ := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [strong] using (show 0 ≤ c+w-(v (i.castAdd k))⁻¹ by linarith [hstrong i])
    · simpa [strong] using sub_nonneg.mpr (hweak i)
  have hpos : (orientation (fun j => c+strong j-(v j)⁻¹) O).PosSemidef :=
    (posSemidef_diagonal_iff.mpr he).mul_mul_conjTranspose_same O
  have hs : orientation strong O = w • (U*Uᵀ) := by
    ext i j
    rw [pairtail_orient_entry, Fin.sum_univ_add]
    simp only [strong,Fin.addCases_left,Fin.addCases_right,col,mul_zero,zero_mul,
      Finset.sum_const_zero,add_zero,Matrix.smul_apply,smul_eq_mul,mul_apply,
      Matrix.transpose_apply,Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    ring
  have dd : diagonal (fun j => c+strong j-(v j)⁻¹) =
      c • (1 : Square (s+k)) + diagonal strong - diagonal (fun j => (v j)⁻¹) := by
    ext i j
    by_cases h : i=j <;> simp [diagonal_apply,one_apply,h]
  refine ⟨O,hO,col,?_⟩
  rw [inverse_orientation _ hO _ (fun i => (hv i).ne'), ←hs]
  simpa only [orientation,dd,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,mul_one,show O*Oᵀ=1 from mul_eq_one_comm.mp hO] using hpos

/-- Physical row scaling converts a uniform bound on squared loadings into a
lower bound on the inverse trace before scaling, for any positive compression. -/
theorem scaled_inverse_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (c : ι → ℝ) (hc : ∀ i,c i ≠ 0)
    (a : ℝ) (ha : ∀ i, a ≤ (c i)^2) :
    a*(diagonal c * A * diagonal c)⁻¹.trace ≤ A⁻¹.trace := by
  have dinv : (diagonal c)⁻¹ = diagonal (fun i => (c i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal]
    simp [funext (fun i => mul_inv_cancel₀ (hc i)),diagonal_one]
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,dinv]
  change a*(∑ i,(diagonal (fun j => (c j)⁻¹) *
    (A⁻¹ * diagonal (fun j => (c j)⁻¹))) i i) ≤ _
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  have hd := hA.inv.diag_pos (i:=i)
  have h := mul_le_mul_of_nonneg_right (ha i) hd.le
  have hp := sq_pos_of_ne_zero (hc i)
  apply (le_of_mul_le_mul_right (a := (c i)^2) ?_ hp)
  calc
    a*((c i)⁻¹*(A⁻¹ i i*(c i)⁻¹))*(c i)^2 = a*A⁻¹ i i := by
      field_simp [hc i]
    _ ≤ A⁻¹ i i*(c i)^2 := by simpa only [mul_comm] using h

#print axioms population_lift
#print axioms orient_inverse_with_frame
#print axioms scaled_inverse_trace
end VolumePaper.MultiEnd
