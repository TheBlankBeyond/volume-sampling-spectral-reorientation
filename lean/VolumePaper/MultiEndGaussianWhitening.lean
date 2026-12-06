import VolumePaper.MultiEndGaussianNet
import VolumePaper.MultiEndGaussianOperator
import VolumePaper.MultiEndGaussianLowerTail
import VolumePaper.MultiEndGaussianRawWitness

namespace VolumePaper.MultiEnd
open Module Finset Real MeasureTheory ProbabilityTheory Matrix VolumePaper.Model
open scoped BigOperators RealInnerProductSpace

private theorem net_union_cost {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [Fintype ι] (t : ℕ) (card : Fintype.card ι≤129^t) (F : ι→Set Ω)
    (cost : ∀i,μ.real (F i)≤exp (-((t:ℝ)*(1+log 129)))) :
    μ.real (⋃i,F i)≤exp (-(t:ℝ)) := by
  have step := sum_le_sum (s:=univ) (fun i _ => cost i)
  rw [sum_const,card_univ,nsmul_eq_mul] at step
  have nc : (Fintype.card ι:ℝ)≤(129:ℝ)^t := by exact_mod_cast card
  apply ((measureReal_iUnion_fintype_le (μ:=μ) F).trans (step.trans
    (mul_le_mul_of_nonneg_right nc (exp_pos _).le))).trans_eq
  rw [←show exp ((t:ℝ)*log 129)=(129:ℝ)^t by rw [Real.exp_nat_mul,exp_log (by norm_num)],
    ←exp_add]
  congr 1
  ring

/-- The exceptional sample matrices outside the coarse whitening bound
have probability at most 2 exp(-t). Every coefficient and every Gaussian
law used for this bound is derived directly from a finite sphere net. -/
theorem gaussian_whitening_exception (t : ℕ) :
    let E := EuclideanSpace ℝ (Fin t)
    let μ := Measure.pi (fun _ : Fin (4*t) => stdGaussian E)
    ∃ W : Set (Fin (4*t)→E), μ.real W≤2*exp (-(t:ℝ)) ∧
      ∀x∉W,(rawColumns x*(rawColumns x)ᵀ-((t:ℝ)/64) • (1 : Square t)).PosSemidef := by
  classical
  let E := EuclideanSpace ℝ (Fin t)
  let μ := Measure.pi (fun _ : Fin (4*t) => stdGaussian E)
  let ν := Measure.pi (fun _ : Fin (4*t) => gaussianReal 0 1)
  obtain ⟨S,card,unit,cover⟩ := gaussian_whitening_sphere_net t
  let Y (v : E) (x : Fin (4*t)→E) := fun i => ⟪v,x i⟫
  let L := {z : Fin (4*t)→ℝ | (∑i,z i^2)≤(1/64:ℝ)*(4*t:ℕ)}
  let U := {z : Fin (4*t)→ℝ | 9*((4*t:ℕ):ℝ)≤∑i,z i^2}
  have mL : MeasurableSet L := measurableSet_le (by fun_prop) measurable_const
  have mU : MeasurableSet U := measurableSet_le measurable_const (by fun_prop)
  let A (v : S) := Y v.val ⁻¹' L
  let B (v : S) := Y v.val ⁻¹' U
  let W := (⋃v,A v) ∪ (⋃v,B v)
  have law (v : S) := gaussian_row_evaluations v.val (unit v.val v.property) (4*t)
  have smallL (v : S) : μ.real (A v)≤exp (-((t:ℝ)*(1+log 129))) := by
    change μ.real (Y v.val ⁻¹' L)≤_
    rw [←map_measureReal_apply_of_aemeasurable (law v).aemeasurable mL,(law v).map_eq]
    apply (chi_square_lower (by norm_num : (0:ℝ)<1/64) (by norm_num) (4*t)).trans
    apply exp_le_exp.mpr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left gaussian_net_exponents.1 (Nat.cast_nonneg t)]
  have smallU (v : S) : μ.real (B v)≤exp (-((t:ℝ)*(1+log 129))) := by
    change μ.real (Y v.val ⁻¹' U)≤_
    rw [←map_measureReal_apply_of_aemeasurable (law v).aemeasurable mU,(law v).map_eq]
    apply (chi_square_upper (by norm_num : (1:ℝ)<9) (4*t)).trans
    apply exp_le_exp.mpr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left gaussian_net_exponents.2 (Nat.cast_nonneg t)]
  have cnt : Fintype.card S≤129^t := by simpa only [Fintype.card_coe] using card
  have both : μ.real W≤2*exp (-(t:ℝ)) := by
    have un := measureReal_union_le (μ:=μ) (⋃v,A v) (⋃v,B v)
    change μ.real W≤_ at un
    linarith only [un,net_union_cost μ t cnt A smallL,net_union_cost μ t cnt B smallU]
  refine ⟨W,both,?_⟩
  intro x hx
  apply sampling_gram_lower
  apply whitening_from_sphere_net _ S _ (Real.sqrt_nonneg _) cover
  intro v hv
  have safe : (∀w : S,x∉A w) ∧ ∀w : S,x∉B w := by simpa [W] using hx
  have lower := safe.1 ⟨v,hv⟩
  have upper := safe.2 ⟨v,hv⟩
  change ¬ (∑i,⟪v,x i⟫^2)≤(1/64:ℝ)*(4*t:ℕ) at lower
  change ¬ 9*((4*t:ℕ):ℝ)≤∑i,⟪v,x i⟫^2 at upper
  rw [←gaussianSamplingOperator_energy] at lower upper
  push_cast at lower upper
  have sq := Real.sq_sqrt (Nat.cast_nonneg t)
  constructor
  · apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (norm_nonneg _)
    nlinarith only [lt_of_not_ge lower,sq]
  · apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    nlinarith only [lt_of_not_ge upper,sq]

/-- A genuine single tall Gaussian witness with simultaneous row-minor
inverse-trace protection and the coarse absolute whitening factor 1/64.
This supplies the first rough-window event without Davidson--Szarek. -/
theorem gaussian_whitened_raw_witness {t h : ℕ} (ht : 4≤t) (hp : 0<h)
    (size : 3*Real.sqrt t≤h) :
    ∃x : Fin (4*t)→EuclideanSpace ℝ (Fin t),
      (rawColumns x*(rawColumns x)ᵀ-((t:ℝ)/64) • (1 : Square t)).PosSemidef ∧
      ∀{s : ℕ},s≤t → ∀f : Fin s ↪ Fin (4*t),
        let M := rawColumns (x ∘ f)
        (Mᵀ*M).PosDef ∧ (s-h:ℕ)/((7/2:ℝ)*(t-s+h:ℕ))≤(Mᵀ*M)⁻¹.trace := by
  obtain ⟨W,mass,safe⟩ := gaussian_whitening_exception t
  apply (gaussian_raw_gram_witness hp size W ?_).imp
  · rintro x ⟨hx,pd⟩
    exact ⟨safe x hx,pd⟩
  have tp : (4:ℝ)≤t := by exact_mod_cast ht
  have inv (z a : ℝ) (za : a≤z) (ap : 0≤a) : exp (-z)≤1/(1+a) := by
    rw [Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by linarith)
    have ineq := Real.add_one_le_exp z
    linarith
  have e1 := inv t 4 tp (by norm_num)
  have e2 := inv ((t:ℝ)/2) 2 (by linarith) (by norm_num)
  rw [←neg_div] at e2
  linarith

#print axioms gaussian_whitening_exception
#print axioms gaussian_whitened_raw_witness
end VolumePaper.MultiEnd
