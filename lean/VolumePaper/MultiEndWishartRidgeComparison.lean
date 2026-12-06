import VolumePaper.MultiEndWishartConditionalRidge
import VolumePaper.MultiEndWishartSmallTraceEvent

namespace VolumePaper.MultiEnd
open Matrix Real Finset MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators ENNReal

def smallRidgeTrace (n r : ℕ) (z H : ℝ) : Set (RMat n r) :=
  {X | (Xᵀ*X+z • (1 : Square r))⁻¹.trace≤H}

theorem small_ridge_trace_measurable (n r : ℕ) (z H : ℝ) : MeasurableSet (smallRidgeTrace n r z H) := by
  let F (X : Fin n→Fin r→ℝ) := (Matrix.of X)ᵀ*Matrix.of X+z • (1 : Square r)
  apply measurableSet_le (continuous_inverse_trace_measurable F ?_) measurable_const
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun X : Fin n→Fin r→ℝ=>(∑a,X a i*X a j)+z*(1 : Square r) i j)
  fun_prop

theorem gaussian_ridge_augmentation_comparison {n r k N : ℕ} (e : Fin n⊕Fin k≃Fin N)
    {w z H : ℝ} (wp : 0<w) (zp : 0<z) (large : 256≤k) (few : 64*((w+z)*H)≤(k:ℝ)) :
    ENNReal.ofReal (exp (-2*(k:ℝ))/2) * standardArray n r (smallRidgeTrace n r z H) ≤
      standardArray N r (smallRawTrace N r (augmentedTraceBudget w z H k)) := by
  classical
  let h := augmentedTraceBudget w z H k
  let E := smallRawTrace N r h
  let T := splitRows (k:=r) e
  let law := standard_split_rows (k:=r) e
  have me := small_raw_trace_measurable N r h
  rw [←law.measure_preimage me.nullMeasurableSet,Measure.prod_apply (law.measurable me)]
  let S := smallRidgeTrace n r z H
  let p := ENNReal.ofReal (exp (-2*(k:ℝ))/2)
  change p*standardArray n r S≤_
  rw [show p*standardArray n r S=∫⁻X,S.indicator (fun _=>p) X ∂standardArray n r by
    rw [lintegral_indicator (small_ridge_trace_measurable _ _ _ _)]; simp [S]]
  apply lintegral_mono
  intro X
  by_cases hx : X∈S
  · rw [Set.indicator_of_mem hx]
    apply (conditional_gaussian_ridge_augmentation (Xᵀ*X) (Matrix.posSemidef_conjTranspose_mul_self X) wp zp hx large few).trans
    apply measure_mono
    intro Z hz
    change ((T (X,Z))ᵀ*T (X,Z))⁻¹.trace≤h
    have gram : (T (X,Z))ᵀ*T (X,Z)=Xᵀ*X+Zᵀ*Z := by
      ext i j
      change (∑a : Fin N,(fromRows X Z (e.symm a) i)*(fromRows X Z (e.symm a) j))=_
      rw [e.symm.sum_comp (fun a=>(fromRows X Z a i)*(fromRows X Z a j)),Fintype.sum_sum_type]
      rfl
    rw [gram]
    exact hz
  · rw [Set.indicator_of_notMem hx]
    exact zero_le

#print axioms gaussian_ridge_augmentation_comparison
end VolumePaper.MultiEnd
