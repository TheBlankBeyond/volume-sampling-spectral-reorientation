import VolumePaper.CSSPartialPencil
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Matrix.Order

namespace VolumePaper.CSSEnd
open Matrix Polynomial Finset Filter VolumePaper.Ridge
open scoped BigOperators Topology
noncomputable section

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

private theorem minorSum_one (A : Matrix τ τ ℝ) : minorSum 1 A = A.trace := by
  classical
  unfold minorSum Matrix.trace
  symm
  refine sum_bij (fun i _ => ({i}:Finset τ)) ?_ ?_ ?_ ?_
  · simp
  · intro i _ j _ h
    exact singleton_inj.mp h
  · intro J hJ
    obtain ⟨i,rfl⟩ := card_eq_one.mp ((mem_filter.mp hJ).2)
    exact ⟨i,mem_univ _,rfl⟩
  · intro i _
    let J : Finset τ := {i}
    let e : Fin 1 ≃ J := Fintype.equivOfCardEq (by simp [J])
    have ee : (e 0).val = i := mem_singleton.mp (e 0).property
    unfold minor Matrix.diag
    rw [←det_submatrix_equiv_self e, det_fin_one]
    change A i i = A (e 0).val (e 0).val
    rw [ee]

/-- The exact derivative at zero of the partial projection-volume
normalizer, at every positive selection order. -/
theorem css_partial_derivative (U : Matrix ι κ ℝ) (Z : Matrix ι τ ℝ)
    (hU : Uᵀ*U=1) (hZ : Uᵀ*Z=0) {s : ℕ} (hs : 0<s) :
    HasDerivAt (fun b : ℝ => minorSum s (U*Uᵀ+b • (Z*Zᵀ)))
      ((Zᵀ*Z).trace*((Fintype.card κ).choose (s-1):ℝ)) 0 := by
  let a (j : ℕ) := minorSum j (Zᵀ*Z)*((Fintype.card κ).choose (s-j):ℝ)
  let P : ℝ[X] := ∑ j ∈ range (s+1), Polynomial.C (a j)*Polynomial.X^j
  have e (b : ℝ) : P.eval b = minorSum s (U*Uᵀ+b • (Z*Zᵀ)) := by
    rw [css_partial_pencil U Z hU hZ]
    simp only [P, eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,a]
    exact sum_congr rfl (fun _ _ => by ring)
  have coeff : P.coeff 1 = a 1 := by
    simp only [P, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [sum_eq_single 1]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro h
      exact (h (mem_range.mpr (by omega))).elim
  have h := P.hasDerivAt (0:ℝ)
  rw [← coeff_zero_eq_eval_zero, coeff_derivative] at h
  simpa only [Nat.zero_add, Nat.cast_zero, Nat.cast_one, zero_add,mul_one,coeff,a,minorSum_one,
    show (fun b => P.eval b) = _ from funext e] using h

#print axioms css_partial_derivative

private theorem eval_affine_determinant (A B : Matrix τ τ ℝ) (t : ℝ) :
    ((A.map Polynomial.C+(X:ℝ[X]) • B.map Polynomial.C).det).eval t = (A+t • B).det := by
  change (Polynomial.evalRingHom t) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.map_apply, Matrix.add_apply,Matrix.smul_apply]
  exact mul_comm _ _

private theorem affine_det_derivative_exists (A B : Matrix τ τ ℝ) :
    ∃ d : ℝ, HasDerivAt (fun t : ℝ => (A+t • B).det) d 0 := by
  let P : ℝ[X] := (A.map Polynomial.C+(X:ℝ[X]) • B.map Polynomial.C).det
  refine ⟨P.derivative.eval 0,?_⟩
  exact (funext (eval_affine_determinant A B)) ▸ P.hasDerivAt 0

private theorem det_perturb_identity (B : Matrix τ τ ℝ) :
    HasDerivAt (fun t : ℝ => ((1:Matrix τ τ ℝ)+t • B).det) B.trace 0 := by
  let P : ℝ[X] := ((1:Matrix τ τ ℝ[X])+(X:ℝ[X]) • B.map Polynomial.C).det
  have e (b : ℝ) : P.eval b = ((1:Matrix τ τ ℝ)+b • B).det := by
    simpa only [Matrix.map_one Polynomial.C Polynomial.C.map_zero Polynomial.C.map_one]
      using eval_affine_determinant (1:Matrix τ τ ℝ) B b
  have h := P.hasDerivAt (0:ℝ)
  rw [←coeff_zero_eq_eval_zero,coeff_derivative] at h
  simpa only [Nat.zero_add,Nat.cast_zero,zero_add,mul_one,P,minorSum_coeff,minorSum_one,
    show (fun b => P.eval b) = _ from funext e] using h

/-- Jacobi's linearization for the nonsingular blocks, including real
matrices that are not symmetric. -/
theorem affine_det_derivative_invertible (A B : Matrix τ τ ℝ) (hA : A.det ≠ 0) :
    HasDerivAt (fun t : ℝ => (A+t • B).det) (A.det*(A⁻¹*B).trace) 0 := by
  have e (t : ℝ) : A.det*((1:Matrix τ τ ℝ)+t • (A⁻¹*B)).det = (A+t • B).det := by
    rw [←det_mul,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,←Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),Matrix.one_mul]
  exact (funext e) ▸ (det_perturb_identity (A⁻¹*B)).const_mul A.det

/-- Singular positive-semidefinite principal blocks contribute a
nonnegative right derivative to the volume average. -/
theorem affine_det_derivative_psd_singular (A B : Matrix τ τ ℝ)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hz : A.det=0) :
    ∃ d : ℝ, 0≤d ∧ HasDerivAt (fun t : ℝ => (A+t • B).det) d 0 := by
  obtain ⟨d,hd⟩ := affine_det_derivative_exists A B
  refine ⟨d,?_,hd⟩
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0<t := ht
  have hp := (hA.add (hB.smul ht'.le)).det_nonneg
  simpa only [zero_add,zero_smul,add_zero,hz,sub_zero,smul_eq_mul] using
    mul_nonneg (inv_nonneg.mpr ht'.le) hp

#print axioms affine_det_derivative_invertible
#print axioms affine_det_derivative_psd_singular

private theorem minorSum_zero (A : Matrix τ τ ℝ) : minorSum 0 A = 1 := by
  classical
  unfold minorSum
  rw [sum_eq_single ∅]
  · simp [minor]
  · intro J hJ hne
    exact (hne (card_eq_zero.mp (mem_filter.mp hJ).2)).elim
  · simp

private theorem partial_normalizer (U : Matrix ι κ ℝ) (Z : Matrix ι τ ℝ)
    (hU : Uᵀ*U=1) (hZ : Uᵀ*Z=0) (s : ℕ) :
    minorSum s (U*Uᵀ) = ((Fintype.card κ).choose s:ℝ) := by
  have h := css_partial_pencil U Z hU hZ s 0
  rw [zero_smul, add_zero, sum_eq_single 0] at h
  · simpa only [pow_zero, minorSum_zero, mul_one, one_mul, Nat.sub_zero] using h
  · intro j _ hj
    simp [zero_pow hj]
  · simp

/-- Actual partial physical subset attaining the covariance-fitting
bound in the CSS proof. Singular subsets are allowed in the determinant
normalizer but excluded from this output. -/
theorem projection_volume_trace_control (U : Matrix ι κ ℝ) (Z : Matrix ι τ ℝ)
    (hU : Uᵀ*U=1) (hZ : Uᵀ*Z=0) {s : ℕ} (hs : 0<s) (hsK : s≤Fintype.card κ) :
    ∃ I : Finset ι, I.card=s ∧
      let A := (U*Uᵀ).submatrix (Subtype.val : I → ι) Subtype.val
      let B := (Z*Zᵀ).submatrix (Subtype.val : I → ι) Subtype.val
      A.det≠0 ∧ (A⁻¹*B).trace ≤
        (Zᵀ*Z).trace*((Fintype.card κ).choose (s-1):ℝ)/((Fintype.card κ).choose s:ℝ) := by
  classical
  let S : Finset (Finset ι) := univ.filter (fun I => I.card=s)
  let A (I : Finset ι) : Matrix I I ℝ := (U*Uᵀ).submatrix Subtype.val Subtype.val
  let B (I : Finset ι) : Matrix I I ℝ := (Z*Zᵀ).submatrix Subtype.val Subtype.val
  let F (I : Finset ι) (t : ℝ) := (A I+t • B I).det
  let d (I : Finset ι) := deriv (F I) 0
  let D : ℝ := (Zᵀ*Z).trace*((Fintype.card κ).choose (s-1):ℝ)
  let Q : ℝ := ((Fintype.card κ).choose s:ℝ)
  have Qa : 0<Q := by
    dsimp [Q]
    exact_mod_cast (Nat.choose_pos hsK)
  have ad (I : Finset ι) : (A I).PosSemidef := by
    simpa [A,Matrix.conjTranspose] using (posSemidef_self_mul_conjTranspose U).submatrix
      (Subtype.val : I → ι)
  have bd (I : Finset ι) : (B I).PosSemidef := by
    simpa [B,Matrix.conjTranspose] using (posSemidef_self_mul_conjTranspose Z).submatrix
      (Subtype.val : I → ι)
  have sumdet : ∑ I ∈ S, (A I).det = Q := partial_normalizer U Z hU hZ s
  have total (t : ℝ) : (∑ I ∈ S, F I t) = minorSum s (U*Uᵀ+t • (Z*Zᵀ)) := by
    apply sum_congr rfl
    intro I _
    rfl
  have each (I : Finset ι) : HasDerivAt (F I) (d I) 0 := by
    obtain ⟨c,h⟩ := affine_det_derivative_exists (A I) (B I)
    change HasDerivAt (F I) c 0 at h
    rwa [←h.deriv] at h
  have td := (HasDerivAt.sum (u:=S) (fun I _ => each I)).deriv
  rw [show (∑ i ∈ S,F i) = fun t => ∑ i ∈ S,F i t by
    funext t; simp] at td
  have totalderiv : ∑ I ∈ S, d I = D := by
    rw [show (fun t => ∑ I ∈ S, F I t) = _ from funext total,
      (css_partial_derivative U Z hU hZ hs).deriv] at td
    exact td.symm
  obtain ⟨J,hJ,hJpos⟩ : ∃ J ∈ S, 0<(A J).det := by
    by_contra! bad
    have z : (∑ I ∈ S, (A I).det) ≤ 0 := by
      exact sum_nonpos bad
    exact (not_lt_of_ge (sumdet.symm ▸ z)) Qa
  by_contra! bad
  have bad' (I : Finset ι) (hI : I ∈ S) (hz : (A I).det≠0) :
      D/Q < ((A I)⁻¹*B I).trace :=
    lt_of_not_ge (fun h => bad I (mem_filter.mp hI).2 ⟨hz,h⟩)
  have hb (I : Finset ι) (hI : I ∈ S) : (D/Q)*(A I).det ≤ d I := by
    by_cases hz : (A I).det=0
    · obtain ⟨c,hc,he⟩ := affine_det_derivative_psd_singular (A I) (B I) (ad I) (bd I) hz
      rw [hz,mul_zero]
      exact hc.trans_eq he.deriv.symm
    · have h := bad' I hI hz
      have hd := (affine_det_derivative_invertible (A I) (B I) hz).deriv
      rw [show d I=(A I).det*((A I)⁻¹*B I).trace from hd, mul_comm (D/Q)]
      exact mul_le_mul_of_nonneg_left h.le (ad I).det_nonneg
  have strict : (D/Q)*(A J).det < d J := by
    have h := bad' J hJ hJpos.ne'
    have hd := (affine_det_derivative_invertible (A J) (B J) hJpos.ne').deriv
    rw [show d J=(A J).det*((A J)⁻¹*B J).trace from hd,mul_comm (D/Q)]
    exact mul_lt_mul_of_pos_left h hJpos
  have contradiction := sum_lt_sum hb ⟨J,hJ,strict⟩
  rw [←mul_sum,sumdet,totalderiv,div_mul_cancel₀ _ Qa.ne'] at contradiction
  exact (lt_irrefl D) contradiction

#print axioms projection_volume_trace_control

/-- The partial CSS head budget specializes the exact volume average to
the coefficient (k−2)/3, with the empty partial subset allowed. -/
theorem css_partial_head_cost (U : Matrix ι κ ℝ) (Z : Matrix ι τ ℝ)
    (hU : Uᵀ*U=1) (hZ : Uᵀ*Z=0) {k : ℕ} (hk : 2≤k)
    (hCard : Fintype.card κ=k) :
    ∃ I : Finset ι, I.card=k-2 ∧
      let A := (U*Uᵀ).submatrix (Subtype.val : I → ι) Subtype.val
      let B := (Z*Zᵀ).submatrix (Subtype.val : I → ι) Subtype.val
      A.det≠0 ∧ (A⁻¹*B).trace ≤ ((k-2:ℕ):ℝ)*(Zᵀ*Z).trace/3 := by
  classical
  by_cases he : k=2
  · rw [he]
    refine ⟨∅,by simp,?_⟩
    haveI : IsEmpty (↥(∅ : Finset ι)) := ⟨fun i => (Finset.notMem_empty i.val) i.property⟩
    simp [Matrix.trace]
  have hs : 0<k-2 := by omega
  obtain ⟨I,hI,hJ⟩ := projection_volume_trace_control U Z hU hZ hs (by rw [hCard]; omega)
  refine ⟨I,hI,hJ.1,?_⟩
  apply hJ.2.trans_eq
  rw [hCard]
  have hprec := Nat.choose_succ_right_eq k (k-2-1)
  rw [show k-2-1+1=k-2 by omega,show k-(k-2-1)=3 by omega] at hprec
  have hcon : (k.choose (k-2):ℝ)*((k-2:ℕ):ℝ)=(k.choose (k-2-1):ℝ)*3 := by
    exact_mod_cast hprec
  have hp : (k.choose (k-2):ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k-2≤k)).ne'
  field_simp [hp]
  linarith only [congrArg (fun x : ℝ => (Zᵀ*Z).trace*x) hcon]

#print axioms css_partial_head_cost
end
end VolumePaper.CSSEnd
