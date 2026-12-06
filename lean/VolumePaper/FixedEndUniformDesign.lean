import VolumePaper.FixedEndGame
import VolumePaper.ProjectorLimit

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model
open scoped BigOperators Topology Classical

/-- A compact real frame family with a feasible word at every point has
one uniform inverse-trace bound. The least cost of the word need not
be continuous across singular words. -/
theorem uniform_regularized_frame_words {m r k : ℕ} (D : Square r)
    (hD : D.PosSemidef)
    (feasible : ∀ W : RMat m r, Parseval W → ∃ f : Fin k → Fin m,
      (D+(W.submatrix f id)ᵀ*(W.submatrix f id)).PosDef) :
    ∃ C : ℝ, ∀ W : RMat m r, Parseval W → ∃ f : Fin k → Fin m,
      let M := D+(W.submatrix f id)ᵀ*(W.submatrix f id)
      M.PosDef ∧ M⁻¹.trace<C := by
  let S := {W : RMat m r | Parseval W}
  let f (W : S) : Fin k → Fin m := (feasible W.val W.property).choose
  let M (W : S) (U : RMat m r) := D+(U.submatrix (f W) id)ᵀ*(U.submatrix (f W) id)
  have hp (W : S) : (M W W.val).PosDef := (feasible W.val W.property).choose_spec
  let q (W : S) := (M W W.val)⁻¹.trace+1
  let V (W : S) := interior {U : RMat m r | (M W U).det≠0 ∧ (M W U)⁻¹.trace<q W}
  have cont (W : S) : Continuous (M W) := by
    dsimp only [M]
    fun_prop
  have hV (W : S) : W.val ∈ V W := by
    have hd := (hp W).det_pos.ne'
    have p₀ : ∀ᶠ U in 𝓝 W.val, (M W U).det≠0 :=
      (cont W).matrix_det.continuousAt.eventually_ne hd
    have hinv : ContinuousAt (fun U => (M W U)⁻¹) W.val := by
      refine (show ContinuousAt (fun A : Square r => A⁻¹) (M W W.val) from ?_).comp
        (cont W).continuousAt
      apply continuousAt_matrix_inv
      simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hd
    have ht : ContinuousAt (fun U => (M W U)⁻¹.trace) W.val :=
      (continuous_id.matrix_trace.continuousAt).comp hinv
    have p₁ : ∀ᶠ U in 𝓝 W.val, (M W U)⁻¹.trace<q W :=
      ht.eventually_lt continuousAt_const (lt_add_of_pos_right _ (by norm_num))
    exact mem_interior_iff_mem_nhds.mpr (p₀.and p₁)
  have H : S ⊆ ⋃ W, V W := fun U hU => Set.mem_iUnion.mpr ⟨⟨U,hU⟩,hV ⟨U,hU⟩⟩
  obtain ⟨T,hT⟩ := (ProjectorLimit.compact_parseval m r).elim_finite_subcover V
    (fun _ => isOpen_interior) H
  refine ⟨1+∑ W ∈ T, |q W|,?_⟩
  intro U hU
  obtain ⟨W,hw,hmem⟩ := Set.mem_iUnion₂.mp (hT hU)
  have hu : U ∈ {A : RMat m r | (M W A).det≠0 ∧ (M W A)⁻¹.trace<q W} :=
    interior_subset hmem
  have hU' : (M W U).PosSemidef :=
    hD.add (posSemidef_conjTranspose_mul_self (U.submatrix (f W) id))
  refine ⟨f W,hU'.posDef_iff_det_ne_zero.mpr hu.1,hu.2.trans_le ?_⟩
  exact (le_abs_self _).trans ((single_le_sum (fun W _ => abs_nonneg (q W)) hw).trans
    (le_add_of_nonneg_left (by norm_num)))

#print axioms uniform_regularized_frame_words
end VolumePaper.FixedEnd
