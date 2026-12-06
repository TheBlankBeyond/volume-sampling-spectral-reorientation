import VolumePaper.MultiEndHaarPolarOrbit
import VolumePaper.MultiEndWishartNonsingular

namespace VolumePaper.MultiEnd
open Matrix MeasureTheory VolumePaper.Model
open scoped ENNReal BigOperators

private theorem measurable_entry {Ω : Type*} [MeasurableSpace Ω] {N r : ℕ}
    {F : Ω→RMat N r} (mf : Measurable F) (i : Fin N) (j : Fin r) : Measurable (fun a=>F a i j) :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp mf)

private theorem measurable_times {Ω : Type*} [MeasurableSpace Ω] {N r q : ℕ}
    {F : Ω→RMat N r} {G : Ω→RMat r q} (mf : Measurable F) (mg : Measurable G) :
    Measurable (fun a=>F a*G a) := by
  apply measurable_pi_iff.mpr; intro i
  apply measurable_pi_iff.mpr; intro j
  change Measurable (fun a=>∑k,F a i k*G a k j)
  exact Finset.measurable_sum Finset.univ (fun k _=>(measurable_entry mf i k).mul (measurable_entry mg k j))

private theorem measurable_trans {Ω : Type*} [MeasurableSpace Ω] {N r : ℕ}
    {F : Ω→RMat N r} (mf : Measurable F) : Measurable (fun a=>(F a)ᵀ) :=
  measurable_pi_iff.mpr (fun i=>measurable_pi_iff.mpr (fun j=>measurable_entry mf j i))

/-- The entire Gaussian row Gram has exactly the law obtained from an
independent Haar frame and the Gaussian feature Gram. The proof averages
over a fixed Haar group and only chooses a polar representative pointwise. -/
theorem gaussian_gram_independent_haar_wishart (s r : ℕ) (e : Fin r ↪ Fin (s+r)) :
    let N := s+r
    let μ := standardArray N r
    let ν := haarFrame N r e
    (μ.prod ν).map (fun p : RMat N r × RMat N r=>p.2*(p.1ᵀ*p.1)*p.2ᵀ) =
      μ.map (fun A : RMat N r=>A*Aᵀ) := by
  let N := s+r
  let μ := standardArray N r
  let ν := haarFrame N r e
  let η := orthogonalHaar N
  let mixed (p : RMat N r × RMat N r) := p.2*(p.1ᵀ*p.1)*p.2ᵀ
  let cov (A : RMat N r) := A*Aᵀ
  let rotate (p : RMat N r × RealOrthogonal N) := cov (p.2.val * p.1)
  have mm : Measurable mixed := measurable_times (measurable_times measurable_snd
    (measurable_times (measurable_trans measurable_fst) measurable_fst)) (measurable_trans measurable_snd)
  have mc : Measurable cov := measurable_times measurable_id (measurable_trans measurable_id)
  have mr : Measurable rotate := mc.comp (measurable_times (measurable_subtype_coe.comp measurable_snd) measurable_fst)
  change (μ.prod ν).map mixed = μ.map cov
  ext S ms
  rw [Measure.map_apply mm ms,Measure.map_apply mc ms]
  have int : (μ.prod ν) (mixed ⁻¹' S)=(μ.prod η) (rotate ⁻¹' S) := by
    rw [Measure.prod_apply (mm ms),Measure.prod_apply (mr ms)]
    apply lintegral_congr_ae
    filter_upwards [gaussian_rectangular_full_rank s r] with A rank
    have ps : (Aᵀ*A).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
    obtain ⟨U,pu,factor⟩ := rectangular_polar_gram A (ps.posDef_iff_det_ne_zero.mpr rank)
    let caseSet := (fun W : RMat N r=> W*(Aᵀ*A)*Wᵀ) ⁻¹' S
    have measurableCase : MeasurableSet caseSet :=
      (measurable_times (measurable_times measurable_id (measurable_const (a:=Aᵀ*A))) (measurable_trans measurable_id)) ms
    have law := haar_frame_of_parseval e U pu
    change ν caseSet=η _
    rw [←law.measure_preimage measurableCase.nullMeasurableSet]
    congr 1
    ext Q
    change ((Q.val*U)*(Aᵀ*A)*(Q.val*U)ᵀ∈S) ↔ (cov (Q.val*A)∈S)
    have same : cov (Q.val*A)=Q.val*(A*Aᵀ)*Q.valᵀ := by simp [cov,Matrix.mul_assoc]
    rw [same,factor]
    simp only [transpose_mul,Matrix.mul_assoc]
  rw [int,Measure.prod_apply_symm (mr ms)]
  have fixed (Q : RealOrthogonal N) : μ ((fun A=>(A,Q)) ⁻¹' (rotate ⁻¹' S))=μ (cov ⁻¹' S) :=
    (gaussian_array_left (r:=r) (show Orthogonal Q.val from Q.property.1)).measure_preimage (mc ms).nullMeasurableSet
  simp only [fixed,lintegral_const,measure_univ,mul_one]

#print axioms gaussian_gram_independent_haar_wishart

theorem gaussian_gram_section_average (s r : ℕ) (e : Fin r ↪ Fin (s+r))
    (S : Set (Square (s+r))) (ms : MeasurableSet S) :
    let μ := standardArray (s+r) r
    (∫⁻ U, μ {A | U*(Aᵀ*A)*Uᵀ∈S} ∂haarFrame (s+r) r e)=μ {A | A*Aᵀ∈S} := by
  let N := s+r
  let μ := standardArray N r
  let ν := haarFrame N r e
  let mixed (p : RMat N r×RMat N r) := p.2*(p.1ᵀ*p.1)*p.2ᵀ
  let cov (A : RMat N r) := A*Aᵀ
  have mm : Measurable mixed := measurable_times (measurable_times measurable_snd
    (measurable_times (measurable_trans measurable_fst) measurable_fst)) (measurable_trans measurable_snd)
  have mc : Measurable cov := measurable_times measurable_id (measurable_trans measurable_id)
  have eq := congrArg (fun law : Measure (Square N)=>law S) (gaussian_gram_independent_haar_wishart s r e)
  change (μ.prod ν).map mixed S=μ.map cov S at eq
  rw [Measure.map_apply mm ms,Measure.map_apply mc ms,Measure.prod_apply_symm (mm ms)] at eq
  exact eq

#print axioms gaussian_gram_section_average
end VolumePaper.MultiEnd
