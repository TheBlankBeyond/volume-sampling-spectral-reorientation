import VolumePaper.FixedEndInverseFlatMatrix
import VolumePaper.UniversalAttainment

namespace VolumePaper.FixedEnd
open Finset Matrix VolumePaper.Model VolumePaper.PairTail VolumePaper.Design
noncomputable section

private theorem inverse_trace_reindexed {n k : ℕ} (Q : Square n) (hQ : Q.PosDef)
    (J : Finset (Fin n)) (e : Fin k ≃ J) :
    let f : Fin k ↪ Fin n := ⟨(Subtype.val : J → Fin n) ∘ e,Subtype.val_injective.comp e.injective⟩
    (Q.submatrix f f)⁻¹.trace=(principal Q J)⁻¹.trace := by
  let T := principal Q J
  let E := reindexAlgEquiv ℝ ℝ e.symm
  have p : T.PosDef := hQ.submatrix Subtype.val_injective
  have tr : (E T)⁻¹=E T⁻¹ := Matrix.inv_eq_right_inv (by
    rw [←map_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr p.det_pos.ne'),map_one])
  change (E T)⁻¹.trace=T⁻¹.trace
  rw [tr]
  change (∑ i : Fin k,T⁻¹ (e i) (e i))=∑ i : J,T⁻¹ i i
  exact e.sum_comp (fun i : J => T⁻¹ i i)

theorem inverse_flat_positive {r b : ℕ} (a : Fin r → ℝ) (ha : ∀ j,0<a j)
    (s : ℝ) (hs : 0<s) (hb : 0<b) (i : Fin (r+b)) : 0 < inverseFlatSpectrum a b s i := by
  have pos : 0<(b:ℝ) := by exact_mod_cast hb
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa [inverseFlatSpectrum] using ha j
  · simpa [inverseFlatSpectrum] using div_pos hs pos

/-- The pointwise physical inverse flat estimate after dividing the
residual by the ambient dimension, for every omission count and actual
selected complement. -/
theorem inverse_flat_residual_compare {r b l : ℕ} (hb : 0<b)
    (a : Fin r → ℝ) (ha : ∀ j,0<a j) (s : ℝ) (hs : 0<s)
    (ε : ℝ) (hε : 0≤ε) (hε1 : ε<1)
    (hd : ∀ j,s/(b:ℝ)≤ε*a j) (hn : (r+b:ℕ)*(s/(b:ℝ))≤(1+ε)*s)
    (O : Square (r+b)) (hO : Orthogonal O) (J : Finset (Fin (r+b))) (e : Fin l ≃ J) :
    let V : RMat (r+b) r := Real.sqrt ((r+b:ℕ):ℝ) • O.submatrix id (Fin.castAdd b)
    let score := inverseRidge s (diagonal (fun j => Real.sqrt (a j)))
      (V.submatrix ((Subtype.val : J → Fin (r+b)) ∘ e) id)
    let K := orientation (fun i => (inverseFlatSpectrum a b s i)⁻¹) O
    score/(1+ε) ≤ (residual K Jᶜ)/((r+b:ℕ):ℝ) ∧
      (residual K Jᶜ)/((r+b:ℕ):ℝ) ≤ score/(1-ε) := by
  let w := inverseFlatSpectrum a b s
  have wp := inverse_flat_positive a ha s hs hb
  let f : Fin l ↪ Fin (r+b) := ⟨(Subtype.val : J → Fin (r+b)) ∘ e,Subtype.val_injective.comp e.injective⟩
  have sandwich := inverse_flat_ridge_sandwich hb a ha s hs ε hε hε1 hd hn O hO f
  have mean := inverse_trace_reindexed (orientation w O) (orientation_posDef _ wp _ hO) J e
  dsimp only at mean sandwich ⊢
  rw [show f=⟨(Subtype.val : J → Fin (r+b)) ∘ e,Subtype.val_injective.comp e.injective⟩ from rfl,mean] at sandwich
  rw [Model.residual,compl_compl,inverse_orientation O hO _ (fun j => inv_ne_zero (wp j).ne')]
  simp only [inv_inv]
  exact sandwich

#print axioms inverse_flat_residual_compare

end
end VolumePaper.FixedEnd
