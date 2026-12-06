import VolumePaper.UniversalHarmonic

namespace VolumePaper.MultiEnd

open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- In a noise pile, the positive eigenvalues are exactly the prescribed
variances. Its missing direction has nonzero loading on every physical row.
Dividing a single observation by this loading gives the same noise variance
(the sum of the pile) at every row. -/
theorem physical_noise_pile {e : ℕ} (w : Fin e → ℝ) (hw : ∀ j, 0 < w j) :
    ∃ O : Square (e+1), Orthogonal O ∧
      let E := orientation (Fin.cons 0 w) O
      E.PosSemidef ∧ (∀ i, (E*O) i 0 = 0) ∧
      ∀ i, O i 0 ≠ 0 ∧ E i i = (∑ j, w j) * (O i 0)^2 ∧
        E i i / (O i 0)^2 = ∑ j, w j := by
  classical
  let a := ∑ j, w j
  obtain ⟨O,hO,hdiag⟩ := orientation_constant_diagonal (Fin.cons (-a) w) 0 (by
    simp [Fin.sum_univ_succ,a])
  let E := orientation (Fin.cons 0 w) O
  have he : ∀ j : Fin (e+1), 0 ≤ Fin.cons (α := fun _ => ℝ) 0 w j := by
    intro j
    refine Fin.cases (by simp) (fun t => ?_) j
    simpa using (hw t).le
  have hpos : E.PosSemidef := (posSemidef_diagonal_iff.mpr he).mul_mul_conjTranspose_same O
  have hEO : E*O = O*diagonal (Fin.cons 0 w) := by
    change O*diagonal _*Oᵀ*O = _
    rw [Matrix.mul_assoc, show Oᵀ*O=1 from hO, mul_one]
  refine ⟨O,hO,hpos,fun i => by rw [hEO, Matrix.mul_diagonal]; simp,?_⟩
  intro i
  have hs := hdiag i
  rw [pairtail_orient_entry, Fin.sum_univ_succ] at hs
  simp only [Fin.cons_zero, Fin.cons_succ] at hs
  have hE : E i i = ∑ j : Fin e, O i j.succ*w j*O i j.succ := by
    simp [E,pairtail_orient_entry,Fin.sum_univ_succ]
  have hd : E i i = a*(O i 0)^2 := by rw [hE]; nlinarith only [hs]
  have nz : O i 0 ≠ 0 := by
    intro hz
    have hzero : (∑ j : Fin e, O i j.succ*w j*O i j.succ) = 0 := by
      have h := hE.symm.trans hd
      simpa [hz] using h
    have allzero := (Finset.sum_eq_zero_iff_of_nonneg (fun (j : Fin e) _ =>
      show 0 ≤ O i j.succ*w j*O i j.succ by
        nlinarith only [mul_nonneg (hw j).le (sq_nonneg (O i j.succ))])).mp hzero
    have zrow (j : Fin e) : O i j.succ = 0 := by
      rcases mul_eq_zero.mp (allzero j (mem_univ j)) with h | h
      · exact (mul_eq_zero.mp h).resolve_right (hw j).ne'
      · exact h
    have norm := congrArg (fun A : Square (e+1) => A i i)
      (show O*Oᵀ=1 from mul_eq_one_comm.mp hO)
    simp [Matrix.mul_apply, Fin.sum_univ_succ, hz, zrow] at norm
  refine ⟨nz,hd,?_⟩
  change E i i / (O i 0)^2 = a
  rw [hd, mul_div_cancel_right₀ _ (pow_ne_zero 2 nz)]

#print axioms physical_noise_pile

end VolumePaper.MultiEnd
