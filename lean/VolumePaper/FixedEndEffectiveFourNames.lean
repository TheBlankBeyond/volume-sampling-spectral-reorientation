import VolumePaper.FixedEndEffectiveRationalSearch
import VolumePaper.FixedEndEffectiveFinitePrefix

namespace VolumePaper.FixedEnd
open Finset VolumePaper.Model

/-- The four finite sentence families accepted by the rational approximation
algorithm. Counts and precision are ordinary integers and thresholds rationals. -/
structure FixedCountDecisions where
  dimension : ℕ→ℕ→ℕ→ℕ→Bool
  directTrial : ℕ→ℕ→ℚ→Bool
  inverseTrial : ℕ→ℕ→ℚ→Bool
  physical : ℕ→ℕ→ℚ→Bool

/-- The required correctness concerns the explicit finite polynomial tests
only. All four predicates are independent of the unrestricted limits. -/
structure FixedCountDecisions.Correct (A : FixedCountDecisions) : Prop where
  dimension : ∀ k p q n,A.dimension k p q n=true ↔ dimensionTest k p q n
  directTrial : ∀ k R (t : ℚ),A.directTrial k R t=true ↔
    1<(t:ℝ) ∨ ∃ (r : Fin (R+1)) (a : Fin r.val→ℝ),0<r.val ∧
      (∀ i,0<a i) ∧ Antitone a ∧ directPolynomialTrial k a t
  inverseTrial : ∀ k R (t : ℚ),A.inverseTrial k R t=true ↔
    ∃ (r : Fin (R+1)) (a : Fin r.val→ℝ),(∀ i,0<a i) ∧ inversePolynomialTrial k a t
  physical : ∀ n k (hk : k<n) (t : ℚ),A.physical n k t=true ↔
    ∃ w : Fin n→ℝ,(∀ i,0<w i) ∧ ¬finitePhysicalSuperlevel (matchedPositions (Fin.castLEEmb hk.le)) w t

def fourNumbersAccurate (k q : ℕ) (a : (ℚ×ℚ)×(ℚ×ℚ)) : Prop :=
  |directInfimum k Set.univ-(a.1.1:ℝ)|<1/(q:ℝ) ∧
    |inverseInfimum k Set.univ-(a.1.2:ℝ)|<1/(q:ℝ) ∧
    |allDimensionInfimum k (fun n => C n k)-(a.2.1:ℝ)|<1/(q:ℝ) ∧
    |allDimensionInfimum k (fun n => C n (n-k))-(a.2.2:ℝ)|<1/(q:ℝ)

private theorem near_approximation {q : ℕ} (hq : 0<q) {x y : ℝ} {a : ℚ}
    (h : |x-y|≤1/((2*q:ℕ):ℝ)) (s : |y-(a:ℝ)|<1/((2*q:ℕ):ℝ)) :
    |x-(a:ℝ)|<1/(q:ℝ) := by
  calc
    _ ≤ |x-y|+|y-(a:ℝ)| := abs_sub_le _ _ _
    _ < 1/((2*q:ℕ):ℝ)+1/((2*q:ℕ):ℝ) := add_lt_add_of_le_of_lt h s
    _ = _ := by push_cast; field_simp; ring

private theorem positive_size_nonnegative {n k : ℕ} (hk : k<n) : 0≤C n k := by
  apply le_csInf (show {z : ℝ | ∃ a : Fin n→ℝ,(∀ i,0<a i) ∧ z=rho a k}.Nonempty from
    ⟨_,fun _ => 1,fun _ => one_pos,rfl⟩)
  rintro _ ⟨a,ha,rfl⟩
  exact div_nonneg (universal_x_nonnegative hk.le _ ha) (universal_y_positive hk _ ha).le

private def minCut (a b : ℚ→Bool) (t : ℚ) : Bool := a t || b t

private theorem min_cut_spec {x y : ℝ} (a b : ℚ→Bool)
    (ca : ∀ t,a t=true ↔ x<(t:ℝ)) (cb : ∀ t,b t=true ↔ y<(t:ℝ)) :
    ∀ t,minCut a b t=true ↔ min x y<(t:ℝ) := by
  intro t
  simp [minCut,ca,cb]

/-- Executable, uniform rational approximations to the four original physical
quantities, conditional on decisions for the four specified finite sentence
families. All mathematical termination proofs are internal. -/
private noncomputable def fourNamesVerified (A : FixedCountDecisions) (h : A.Correct)
    {k q : ℕ} (hk : 0<k) (hq : 0<q) :
    {a : (ℚ×ℚ)×(ℚ×ℚ) // fourNumbersAccurate k q a} := by
  let m := 2*q
  have mp : 0<m := by dsimp [m]; omega
  let R := effectiveDirectCutoff k m
  let S := effectiveInverseCutoff k (effectiveWorkingSize k m)
  let G := directInfimum k (Set.Iic R)
  let H := inverseInfimum k (Set.Iic S)
  let D := A.directTrial k R
  let E := A.inverseTrial k S
  have d t : D t=true ↔ G<(t:ℝ) := (h.directTrial k R t).trans ((bounded_infimum_polynomial_cuts hk R t).1).symm
  have e t : E t=true ↔ H<(t:ℝ) := (h.inverseTrial k S t).trans ((bounded_infimum_polynomial_cuts hk S t).2).symm
  let n := dimensionFromDecision hk (by decide : 0<1) mp (A.dimension k 1 m) (h.dimension k 1 m)
  have pass : dimensionTest k 1 m n := (h.dimension k 1 m n).mp (first_accepted_dimension_spec _ _)
  let F := fun j => C j k
  let J := fun j => C j (j-k)
  let U := fun j => A.physical j k
  let V := fun j => A.physical j (j-k)
  have u j (kj : k<j) (t : ℚ) : U j t=true ↔ F j<(t:ℝ) :=
    (h.physical j k kj t).trans ((finite_physical_polynomial_cuts kj t).1).symm
  have v j (kj : k<j) (t : ℚ) : V j t=true ↔ J j<(t:ℝ) := by
    have fit : j-k<j := by omega
    exact (h.physical j (j-k) fit t).trans ((finite_physical_polynomial_cuts fit t).1).symm
  let PU := prefixCutDecision k n U
  let PV := prefixCutDecision k n V
  have pu (t : ℚ) : PU t=true ↔ finitePrefix k n F<(t:ℝ) :=
    prefix_cut_decision_spec F (fun j hj => positive_size_nonnegative hj) U u t
  have pv (t : ℚ) : PV t=true ↔ finitePrefix k n J<(t:ℝ) :=
    prefix_cut_decision_spec J (fun j hj => positive_size_nonnegative (show j-k<j by omega)) V v t
  let W := minCut PU D
  let Z := minCut PV E
  have w := min_cut_spec PU D pu d
  have z := min_cut_spec PV E pv e
  refine ⟨((rationalFromCertifiedGrid m D (grid_contains_target mp _ D d),
    rationalFromCertifiedGrid m E (grid_contains_target mp _ E e)),
    (rationalFromCertifiedGrid m W (grid_contains_target mp _ W w),
    rationalFromCertifiedGrid m Z (grid_contains_target mp _ Z z))),?_⟩
  have lr := effective_unrestricted_limit_brackets hk (by decide : 0<1) mp
  have infs := effective_all_dimension_infima hk (by decide : 0<1) mp pass
  norm_num only [Nat.cast_one] at infs lr
  exact ⟨near_approximation hq lr.1 (rational_from_cuts_spec mp D d),
    near_approximation hq lr.2 (rational_from_cuts_spec mp E e),
    near_approximation hq infs.1 (rational_from_cuts_spec mp W w),
    near_approximation hq infs.2 (rational_from_cuts_spec mp Z z)⟩

inductive FixedCountQuantity
  | directLimit | inverseLimit | directInfimum | inverseInfimum

def fixedCountCut (A : FixedCountDecisions) (k m n : ℕ) : FixedCountQuantity → ℚ→Bool
  | .directLimit => A.directTrial k (effectiveDirectCutoff k m)
  | .inverseLimit => A.inverseTrial k (effectiveInverseCutoff k (effectiveWorkingSize k m))
  | .directInfimum => minCut (prefixCutDecision k n (fun j => A.physical j k))
      (A.directTrial k (effectiveDirectCutoff k m))
  | .inverseInfimum => minCut (prefixCutDecision k n (fun j => A.physical j (j-k)))
      (A.inverseTrial k (effectiveInverseCutoff k (effectiveWorkingSize k m)))

private theorem fixed_count_cut_grid (A : FixedCountDecisions) (h : A.Correct) {k m : ℕ}
    (hk : 0<k) (hm : 0<m) (n : ℕ) (t : FixedCountQuantity) :
    ∃ i,rationalGridTest m (fixedCountCut A k m n t) i=true := by
  let R := effectiveDirectCutoff k m
  let S := effectiveInverseCutoff k (effectiveWorkingSize k m)
  have d (r : ℚ) : A.directTrial k R r=true ↔ directInfimum k (Set.Iic R)<(r:ℝ) :=
    (h.directTrial k R r).trans ((bounded_infimum_polynomial_cuts hk R r).1).symm
  have e (r : ℚ) : A.inverseTrial k S r=true ↔ inverseInfimum k (Set.Iic S)<(r:ℝ) :=
    (h.inverseTrial k S r).trans ((bounded_infimum_polynomial_cuts hk S r).2).symm
  have f {j l : ℕ} (fit : l<j) (r : ℚ) : A.physical j l r=true ↔ C j l<(r:ℝ) :=
    (h.physical j l fit r).trans ((finite_physical_polynomial_cuts fit r).1).symm
  cases t with
  | directLimit => exact grid_contains_target hm _ _ d
  | inverseLimit => exact grid_contains_target hm _ _ e
  | directInfimum =>
    have pc := prefix_cut_decision_spec (n:=n) (fun j => C j k) (fun j hj => positive_size_nonnegative hj)
      (fun j => A.physical j k) (fun j hj r => f hj r)
    exact grid_contains_target hm _ _ (min_cut_spec _ _ pc d)
  | inverseInfimum =>
    have pc := prefix_cut_decision_spec (k:=k) (n:=n) (fun j => C j (j-k))
      (fun j hj => positive_size_nonnegative (show j-k<j by omega))
      (fun j => A.physical j (j-k)) (fun j hj r => f (by omega) r)
    exact grid_contains_target hm _ _ (min_cut_spec _ _ pc e)

/-- This uniform algorithm takes only Boolean decisions and natural inputs.
It returns rational approximants to both limits and both infima over n. -/
def fixedCountNamesFromDecisions (A : FixedCountDecisions) (h : A.Correct) {k q : ℕ}
    (hk : 0<k) (hq : 0<q) : (ℚ×ℚ)×(ℚ×ℚ) :=
  let m := 2*q
  have hm : 0<m := by dsimp [m]; omega
  let n := dimensionFromDecision hk (by decide : 0<1) hm (A.dimension k 1 m) (h.dimension k 1 m)
  let a := fun t => rationalFromCertifiedGrid m (fixedCountCut A k m n t) (fixed_count_cut_grid A h hk hm n t)
  ((a .directLimit,a .inverseLimit),(a .directInfimum,a .inverseInfimum))

theorem fixed_count_names_spec (A : FixedCountDecisions) (h : A.Correct) {k q : ℕ}
    (hk : 0<k) (hq : 0<q) : fourNumbersAccurate k q (fixedCountNamesFromDecisions A h hk hq) :=
  (fourNamesVerified A h hk hq).property

end VolumePaper.FixedEnd

