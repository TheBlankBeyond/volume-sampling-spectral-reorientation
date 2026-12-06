import VolumePaper.FixedRidgeBounds
import Mathlib.Analysis.Matrix.Order

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.ProjectorLimit VolumePaper.Design
open scoped BigOperators

/-- A singular positive semidefinite Gram has a full resolvent pole, with
its exact finite coefficient, at every positive regularization parameter. -/
theorem singular_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.PosSemidef) (hs : G.det=0) {D : ℝ} (hD : 0<D) :
    D⁻¹ ≤ (D • (1 : Matrix ι ι ℝ)+G)⁻¹.trace := by
  classical
  have prod := hG.1.det_eq_prod_eigenvalues
  rw [hs] at prod
  have p : ∏ i, hG.1.eigenvalues i = 0 := by simpa using prod.symm
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp p
  have hn (i) : 0<D+hG.1.eigenvalues i := add_pos_of_pos_of_nonneg hD (hG.eigenvalues_nonneg i)
  rw [trace_resolvent hG.1 D (fun i => (hn i).ne')]
  have bound := single_le_sum (s:=univ) (f:=fun i => (D+hG.1.eigenvalues i)⁻¹)
    (fun i _ => (inv_pos.mpr (hn i)).le) (mem_univ j)
  simpa [hj] using bound

/-- A lower bound on the unregularized inverse trace transfers with the
exact rational factor under regularization, without a condition-number bound. -/
theorem nonsingular_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℝ} (hG : G.PosDef) {b D : ℝ}
    (hb : 0≤b) (hle : b≤G⁻¹.trace) (hD : 0<D) :
    b/(1+D*b) ≤ (D • (1 : Matrix ι ι ℝ)+G)⁻¹.trace := by
  let y := hG.1.eigenvalues
  let z (i : ι) := (y i)⁻¹
  let S := ∑ i,z i
  have hy (i) : 0<y i := hG.eigenvalues_pos i
  have hz (i) : 0<z i := inv_pos.mpr (hy i)
  have ht : G⁻¹.trace = S := by
    simpa [y,z,S] using trace_resolvent hG.1 0 (by simpa using fun i => (hy i).ne')
  have hs : b≤S := hle.trans_eq ht
  have he (i) : z i/(1+D*z i) = (D+y i)⁻¹ := by
    have h' := hy i
    dsimp only [z]
    field_simp
    ring
  have hlocal (i) : z i/(1+D*S) ≤ (D+y i)⁻¹ := by
    rw [← he]
    apply div_le_div_of_nonneg_left (hz i).le (by positivity [hz i])
    have bound := single_le_sum (s:=univ) (f:=z) (fun i _ => (hz i).le) (mem_univ i)
    change z i≤S at bound
    linarith only [mul_le_mul_of_nonneg_left bound hD.le]
  have ht := sum_le_sum (s:=univ) (fun i _ => hlocal i)
  rw [←sum_div] at ht
  rw [trace_resolvent hG.1 D (fun i => (add_pos hD (hy i)).ne')]
  exact (VolumePaper.MatchedRay.positive_fraction_monotone hb hs hD.le).trans ht

/-- A square physical tuple, including repeated labels, obeys the single
block basis-cost bound of both multilevel constructions. -/
theorem tuple_regularized_trace {h t : ℕ} (U : RMat h t) (f : Fin t → Fin h)
    {D w : ℝ} (hD : 0<D) (hw : 0<w) :
    let X := U.submatrix f id
    basisCost U/(w+D*basisCost U) ≤
      (D • (1 : Square t) + w • (X*Xᵀ))⁻¹.trace := by
  let X := U.submatrix f id
  let G := X*Xᵀ
  let b := basisCost U
  have hb : 0≤b := VolumePaper.Ridge.basisCost_nonneg U
  have hg : G.PosSemidef := Matrix.posSemidef_self_mul_conjTranspose X
  have hd : 0<w+D*b := add_pos_of_pos_of_nonneg hw (mul_nonneg hD.le hb)
  by_cases hs : G.det=0
  · have hz := singular_resolvent (hg.smul hw.le) (D:=D) (by
      rw [det_smul,hs,mul_zero]) hD
    refine le_trans ?_ hz
    change b/(w+D*b) ≤ D⁻¹
    apply (div_le_iff₀ hd).mpr
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ hD).mpr
    linarith
  · have hu : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_iff_ne_zero.mpr hs)
    have hpos := hg.posDef_iff_isUnit.mpr hu
    have hc : b ≤ G⁻¹.trace := by
      have xdet : X.det≠0 := by
        have h : (X*Xᵀ).det≠0 := hs
        rw [det_mul,det_transpose] at h
        exact left_ne_zero_of_mul h
      have mem : G⁻¹.trace ∈ tupleCosts U := ⟨f,xdet,rfl⟩
      rw [tupleCosts_eq_physicalCosts] at mem
      exact csInf_le (physicalCosts_finite U).bddBelow mem
    have hscaled : b/w ≤ (w • G)⁻¹.trace := by
      rw [inv_smul_real _ hw.ne' hs,trace_smul]
      simpa [div_eq_inv_mul] using mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hw.le)
    have H := nonsingular_resolvent (hpos.smul hw) (div_nonneg hb hw.le) hscaled hD
    refine le_trans ?_ H
    change b/(w+D*b) ≤ b/w/(1+D*(b/w))
    apply le_of_eq
    field_simp

#print axioms singular_resolvent
#print axioms nonsingular_resolvent
#print axioms tuple_regularized_trace
end VolumePaper.MultiEnd
