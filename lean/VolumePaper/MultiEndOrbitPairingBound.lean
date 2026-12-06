import VolumePaper.MultiEndHaarPhysicalPairing
import VolumePaper.MultiEndHaarWishartLaw

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators ENNReal

/-- A separate rotation for each fixed observation pattern may be integrated
out using invariance of that pattern's law; no joint conditional eigenbasis
or choice of measurable diagonalizers enters the estimate. -/
theorem invariant_orbit_probability {Ω G : Type*} [MeasurableSpace Ω] [MeasurableSpace G]
    (μ : Measure Ω) (ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (rot : Ω×G→Ω) (mr : Measurable rot)
    (fixed : ∀g,MeasurePreserving (fun x=>rot (x,g)) μ μ)
    (F : Set Ω) (mf : MeasurableSet F) (p z : ℝ≥0∞) (fin : p≠⊤)
    (sections : ∀x,p*ν {g | rot (x,g)∈F}≤z) : p*μ F≤z := by
  let E := rot ⁻¹' F
  have eq : (μ.prod ν) E=μ F := by
    rw [Measure.prod_apply_symm (mr mf)]
    have he (g : G) : μ ((fun x=>(x,g)) ⁻¹' E)=μ F := (fixed g).measure_preimage mf.nullMeasurableSet
    change (∫⁻g,μ ((fun x=>(x,g)) ⁻¹' E) ∂ν)=μ F
    calc _ = ∫⁻_g,μ F ∂ν := lintegral_congr he
         _ = _ := by simp
  rw [←eq,Measure.prod_apply (mr mf),←lintegral_const_mul' _ _ fin]
  calc _ ≤ ∫⁻_x,z ∂μ := lintegral_mono sections
       _ = _ := by simp

/-- Invariant finite-dimensional covariance pairing with a deterministic
trace gate. A trace failure and a pairing failure can be counted separately. -/
theorem invariant_covariance_pairing {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (s L : ℕ) (lp : 0<L) (w : Fin (s+L)→ℝ) (A : Ω→Square (s+L))
    (rot : Ω×RealOrthogonal (s+L)→Ω) (mr : Measurable rot)
    (fixed : ∀g,MeasurePreserving (fun x=>rot (x,g)) μ μ)
    (conj : ∀x g,A (rot (x,g))=g.valᵀ*A x*g.val)
    (ms : Measurable A) (ps : ∀x,(A x).PosSemidef)
    {m c δ H : ℝ} (mp : 0<m) (cp : 0<c) (dp : 0<δ) (ds : δ<1)
    (wn : ∀i,0≤w i) (wc : ∀i,w i≤c) (cap : ∀x i,(ps x).isHermitian.eigenvalues i≤m)
    (mass : 0<∑i,w i) (rank : (L:ℝ)*m≤(δ/2)*H) :
    ENNReal.ofReal (δ/4)*μ {x | H≤(A x).trace ∧
      weightedGram w (A x)≤((1-δ)*(∑i,w i)/(s+L:ℕ))*(A x).trace}≤
      ((s+L).choose L:ℝ≥0∞)*ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*∑i,w i))) := by
  let F := {x | H≤(A x).trace ∧ weightedGram w (A x)≤((1-δ)*(∑i,w i)/(s+L:ℕ))*(A x).trace}
  have ent (i j : Fin (s+L)) : Measurable (fun x=>A x i j) :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp ms)
  have tr : Measurable (fun x=>(A x).trace) := Finset.measurable_sum univ (fun i _=>ent i i)
  have wg : Measurable (fun x=>weightedGram w (A x)) :=
    Finset.measurable_sum univ (fun i _=>measurable_const.mul (ent i i))
  have mf : MeasurableSet F := (measurableSet_le measurable_const tr).inter
    (measurableSet_le wg (measurable_const.mul tr))
  apply invariant_orbit_probability μ (orthogonalHaar (s+L)) rot mr fixed F mf _ _ ENNReal.ofReal_ne_top
  intro x
  have same (g : RealOrthogonal (s+L)) : (A (rot (x,g))).trace=(A x).trace := by
    rw [conj,Matrix.trace_mul_cycle,show g.val*g.valᵀ=1 from g.property.2,Matrix.one_mul]
  by_cases high : H≤(A x).trace
  · have C := rotated_covariance_pairing_bound s L lp w (A x) (ps x) mp cp dp ds wn wc (cap x)
      mass (rank.trans (mul_le_mul_of_nonneg_left high (by positivity)))
    apply (mul_le_mul_left' (measure_mono ?_) _).trans C
    intro g h
    have hh := h.2
    rw [same,conj] at hh
    exact hh
  · have empty : {g | rot (x,g)∈F}=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro g hg
      exact high ((same g) ▸ hg.1)
    simp [empty]

#print axioms invariant_covariance_pairing
end VolumePaper.MultiEnd
