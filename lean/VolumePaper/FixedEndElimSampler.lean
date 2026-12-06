import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Data.Sign.Basic

/- Adapted from the local OAI Release061 formalization for the pinned Lean 4.30 project. -/
namespace VolumePaper.FixedEnd.Elimination
open Polynomial Set Filter
open scoped Topology BigOperators Classical
noncomputable section

open Polynomial Set Filter
open scoped Topology BigOperators Classical

noncomputable def criticalSampler (P : ℝ[X]) : ℝ[X] :=
  P.derivative + X * (X * P.derivative - C (P.natDegree+1 : ℝ) * P)

noncomputable def decayWeight (P : ℝ[X]) (x : ℝ) : ℝ :=
  (P.eval x)^2 / (1+x^2)^(P.natDegree+1)

lemma X_derivative_coeff (P : ℝ[X]) (n : ℕ) :
    (X * P.derivative).coeff n = (n : ℝ)*P.coeff n := by
  cases n with
  | zero => simp
  | succ n => simp [coeff_X_mul,coeff_derivative,mul_comm]

lemma criticalSampler_top_coeff (P : ℝ[X]) :
    (criticalSampler P).coeff (P.natDegree+1) = -P.leadingCoeff := by
  rw [criticalSampler,coeff_add,coeff_X_mul,coeff_sub,X_derivative_coeff,coeff_C_mul]
  have hz : P.derivative.coeff (P.natDegree+1) = 0 := by
    rw [coeff_derivative,coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < P.natDegree+1+1),zero_mul]
  rw [hz,coeff_natDegree]
  ring

lemma criticalSampler_ne_zero {P : ℝ[X]} (hP : P ≠ 0) : criticalSampler P ≠ 0 := by
  intro hz
  have h := criticalSampler_top_coeff P
  rw [hz,coeff_zero,eq_comm,neg_eq_zero] at h
  exact leadingCoeff_ne_zero.mpr hP h

lemma decayWeight_continuous (P : ℝ[X]) : Continuous (decayWeight P) := by
  apply Continuous.div
  · exact P.continuous.pow 2
  · fun_prop
  · intro x
    exact pow_ne_zero _ (by positivity : (1:ℝ)+x^2 ≠ 0)

lemma decayWeight_tendsto (P : ℝ[X]) : Tendsto (decayWeight P) (cocompact ℝ) (𝓝 0) := by
  let A : ℝ[X] := P^2
  let B : ℝ[X] := (1+X^2)^(P.natDegree+1)
  have hd : A.degree < B.degree := by
    apply degree_lt_degree
    dsimp [A,B]
    rw [natDegree_pow,natDegree_pow]
    have hs : (1+X^2 : ℝ[X]).natDegree = 2 := by
      rw [natDegree_add_eq_right_of_natDegree_lt (by norm_num),natDegree_pow]
      simp
    rw [hs]
    omega
  have ht := Polynomial.div_tendsto_atTop_zero_of_degree_lt A B hd
  have hb := Polynomial.div_tendsto_atBot_zero_of_degree_lt A B hd
  change Tendsto (fun x => (P.eval x)^2 / (1+x^2)^(P.natDegree+1)) _ _
  rw [cocompact_eq_atBot_atTop]
  simpa only [A,B,eval_pow,eval_add,eval_one,eval_X] using hb.sup ht

lemma decayWeight_deriv (P : ℝ[X]) (x : ℝ) :
    HasDerivAt (decayWeight P)
      (2 * P.eval x * (criticalSampler P).eval x /
        (1+x^2)^(P.natDegree+2)) x := by
  have hpos : (1:ℝ)+x^2 ≠ 0 := by positivity
  have hden := ((hasDerivAt_id x).pow 2).const_add 1
  have hd := ((P.hasDerivAt x).pow 2).div
    (hden.pow (P.natDegree+1)) (pow_ne_zero _ hpos)
  apply hd.congr_deriv
  simp only [criticalSampler,eval_add,eval_mul,eval_X,eval_sub,eval_C,
    Pi.pow_apply,id_eq,Nat.add_sub_cancel,Nat.reduceSub,pow_one,
    Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,mul_one]
  rw [show P.natDegree+2 = (P.natDegree+1)+1 by omega]
  simp only [pow_succ]
  field_simp
  ring

open Polynomial Set Filter
open scoped Topology BigOperators Classical

lemma same_sign_of_mul_pos {a b : ℝ} (h : 0 < a*b) :
    SignType.sign a = SignType.sign b := by
  rcases mul_pos_iff.mp h with h | h
  · rw [sign_pos h.1,sign_pos h.2]
  · rw [sign_neg h.1,sign_neg h.2]

theorem sample_nonzero_chamber {ι : Type*} [Fintype ι]
    (Q : ι → ℝ[X]) {x : ℝ} (hx : (∏ i, Q i).eval x ≠ 0) :
    ∃ y : ℝ, (criticalSampler (∏ i, Q i)).eval y = 0 ∧
      ∀ i, SignType.sign ((Q i).eval y) = SignType.sign ((Q i).eval x) := by
  classical
  let P := ∏ i, Q i
  let E : Set ℝ := {y | ∀ i, 0 ≤ (Q i).eval x * (Q i).eval y}
  have hEc : IsClosed E := by
    simp only [E,setOf_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      ((Q i).continuous.const_mul ((Q i).eval x))
  have hxE : x ∈ E := fun i => mul_self_nonneg _
  have hxp : 0 < decayWeight P x := by
    exact div_pos (sq_pos_of_ne_zero hx) (by positivity)
  have hbound : ∀ᶠ t in cocompact ℝ ⊓ 𝓟 E, decayWeight P t ≤ decayWeight P x := by
    exact Filter.Eventually.filter_mono inf_le_left
      (((decayWeight_tendsto P).eventually (gt_mem_nhds hxp)).mono fun _ h => h.le)
  obtain ⟨y,hyE,hmax⟩ := (decayWeight_continuous P).continuousOn.exists_isMaxOn' hEc hxE hbound
  have hyp : 0 < decayWeight P y := hxp.trans_le (hmax hxE)
  have hyP : P.eval y ≠ 0 := by
    intro hy
    simp [decayWeight,hy] at hyp
  have hxQ : ∀ i, (Q i).eval x ≠ 0 := by
    simpa only [eval_prod,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies] using hx
  have hyQ : ∀ i, (Q i).eval y ≠ 0 := by
    simpa only [P,eval_prod,Finset.prod_ne_zero_iff,Finset.mem_univ,true_implies] using hyP
  have hstrict : ∀ i, 0 < (Q i).eval x * (Q i).eval y := by
    intro i
    exact lt_of_le_of_ne (hyE i) (Ne.symm (mul_ne_zero (hxQ i) (hyQ i)))
  have hE_nhds : E ∈ 𝓝 y := by
    have each : ∀ i, ∀ᶠ t in 𝓝 y, 0 ≤ (Q i).eval x * (Q i).eval t := by
      intro i
      exact (((Q i).continuous.const_mul ((Q i).eval x)).continuousAt.eventually_const_lt
        (hstrict i)).mono fun _ h => h.le
    exact Filter.eventually_all.mpr each
  have hd := (hmax.isLocalMax hE_nhds).hasDerivAt_eq_zero (decayWeight_deriv P y)
  have hden : (1+y^2)^(P.natDegree+2) ≠ 0 := pow_ne_zero _ (by positivity)
  have hz : (criticalSampler P).eval y = 0 := by
    rw [div_eq_zero_iff] at hd
    exact (mul_eq_zero.mp (hd.resolve_right hden)).resolve_left (mul_ne_zero (by norm_num) hyP)
  exact ⟨y,hz,fun i => (same_sign_of_mul_pos (hstrict i)).symm⟩

theorem sample_all_chambers {ι : Type*} [Fintype ι]
    (Q : ι → ℝ[X]) (hQ : ∀ i, Q i ≠ 0) :
    let R := (∏ i, Q i) * criticalSampler (∏ i, Q i)
    R ≠ 0 ∧ ∀ x : ℝ, ∃ y : ℝ, R.eval y = 0 ∧
      ∀ i, SignType.sign ((Q i).eval y) = SignType.sign ((Q i).eval x) := by
  classical
  have hP : (∏ i, Q i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hQ i)
  refine ⟨mul_ne_zero hP (criticalSampler_ne_zero hP),fun x => ?_⟩
  by_cases hx : (∏ i, Q i).eval x = 0
  · exact ⟨x,by simp [eval_mul,hx],fun _ => rfl⟩
  · obtain ⟨y,hy,hs⟩ := sample_nonzero_chamber Q hx
    exact ⟨y,by simp [eval_mul,hy],hs⟩

end
end VolumePaper.FixedEnd.Elimination
