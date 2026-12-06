import VolumePaper.FrameExtension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

namespace VolumePaper.Model
open Matrix Finset
open scoped BigOperators

private noncomputable def planeRows {n : ℕ} (i j : Fin n) (c s : ℝ) : Square n :=
  fun p q =>
    if p = i then (if q = i then c else 0) + (if q = j then s else 0)
    else if p = j then (if q = i then -s else 0) + (if q = j then c else 0)
    else if q = p then 1 else 0

private theorem sum_planeRows {n : ℕ} (i j p : Fin n) (c s : ℝ) (f : Fin n → ℝ) :
    ∑ q, planeRows i j c s p q * f q =
      if p = i then c*f i + s*f j
      else if p = j then -s*f i + c*f j else f p := by
  classical
  by_cases hi : p=i <;> by_cases hj : p=j <;>
    simp [planeRows, hi, hj, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem planeRows_orthogonal {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (c s : ℝ) (h : c^2+s^2=1) : Orthogonal (planeRows i j c s) := by
  apply mul_eq_one_comm.mp
  ext p q
  change (∑ b, planeRows i j c s p b * planeRows i j c s q b) = _
  rw [sum_planeRows]
  by_cases pi : p=i <;> by_cases pj : p=j <;> by_cases qi : q=i <;> by_cases qj : q=j <;>
    simp_all [planeRows, Matrix.one_apply, eq_comm] <;> nlinarith

private theorem plane_diag {n : ℕ} (A : Square n) (i j p : Fin n) (c s : ℝ)
    (hij : i ≠ j) :
    (planeRows i j c s * A * (planeRows i j c s).transpose) p p =
      if p = i then c*(c*A i i+s*A j i)+s*(c*A i j+s*A j j)
      else if p = j then -s*(-s*A i i+c*A j i)+c*(-s*A i j+c*A j j)
      else A p p := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  conv_lhs => enter [2,q]; rw [mul_comm]
  rw [sum_planeRows]
  simp_rw [sum_planeRows]
  by_cases hi : p=i <;> by_cases hj : p=j <;> simp_all

private theorem signs_of_nonconstant {n : ℕ} (d : Fin n → ℝ) (a : ℝ)
    (ht : (∑ i, d i) = n*a) (h : ¬ ∀ i, d i = a) :
    (∃ i, d i < a) ∧ (∃ j, a < d j) := by
  classical
  push_neg at h
  obtain ⟨p,hp⟩ := h
  have ht' : (∑ i, d i) = ∑ _i : Fin n, a := by simpa using ht
  constructor
  · by_contra! h'
    have hlt := Finset.sum_lt_sum (s:=univ) (f:=fun _ : Fin n => a) (g:=d)
      (fun i _ => h' i) ⟨p,mem_univ _,lt_of_le_of_ne (h' p) hp.symm⟩
    linarith
  · by_contra! h'
    have hlt := Finset.sum_lt_sum (s:=univ) (f:=d) (g:=fun _ : Fin n => a)
      (fun i _ => h' i) ⟨p,mem_univ _,lt_of_le_of_ne (h' p) hp⟩
    linarith

/-- Every real square matrix has a real orthogonal conjugate with all diagonal
entries equal to a specified value whose dimension multiple is the trace. -/
theorem orthogonal_equalize_diagonal {n : ℕ} (A : Square n) (a : ℝ)
    (ht : A.trace = n*a) :
    ∃ O : Square n, Orthogonal O ∧ ∀ i, (O*A*O.transpose) i i = a := by
  classical
  let bad (D : Square n) := univ.filter fun i => D i i ≠ a
  generalize hcount : (bad A).card = b
  induction b using Nat.strong_induction_on generalizing A with
  | h b ih =>
    by_cases hall : ∀ i, A i i = a
    · exact ⟨1,by simp [Orthogonal,Parseval],by simpa using hall⟩
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := signs_of_nonconstant (fun i => A i i) a ht hall
    have hij : i ≠ j := by rintro rfl; linarith
    let f (t : ℝ) := Real.cos t*(Real.cos t*A i i+Real.sin t*A j i) +
      Real.sin t*(Real.cos t*A i j+Real.sin t*A j j)
    have hc : Continuous f := by dsimp [f]; fun_prop
    have h0 : f 0 ≤ a := by simpa [f] using hi.le
    have h1 : a ≤ f (Real.pi/2) := by simpa [f] using hj.le
    obtain ⟨t,_,heq⟩ := intermediate_value_Icc (by positivity : (0:ℝ) ≤ Real.pi/2)
      hc.continuousOn ⟨h0,h1⟩
    let Q := planeRows i j (Real.cos t) (Real.sin t)
    have hQ : Orthogonal Q := planeRows_orthogonal i j hij _ _ (Real.cos_sq_add_sin_sq _)
    let D := Q*A*Q.transpose
    have hd : D i i = a := by simpa [D,Q,plane_diag,hij,f] using heq
    have hkeep (p : Fin n) (pi : p ≠ i) (pj : p ≠ j) : D p p = A p p := by
      simp [D,Q,plane_diag,hij,pi,pj]
    have hb : bad D ⊂ bad A := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
      · intro p hp
        simp only [bad,mem_filter,mem_univ,true_and] at hp ⊢
        by_cases pi : p=i
        · subst p; exact hi.ne
        by_cases pj : p=j
        · subst p; exact hj.ne'
        rwa [hkeep p pi pj] at hp
      · intro eq
        have hiA : i ∈ bad A := by simp [bad,hi.ne]
        rw [← eq] at hiA
        simpa [bad,hd] using hiA
    have hD : D.trace = n*a := by
      rw [show D = Q*A*Q.transpose from rfl, Matrix.trace_mul_cycle,show Q.transpose*Q=1 from hQ,
        Matrix.one_mul,ht]
    obtain ⟨P,hP,hPd⟩ := ih (bad D).card (hcount ▸ Finset.card_lt_card hb) D hD rfl
    refine ⟨P*Q, ?_, ?_⟩
    · unfold Orthogonal Parseval at *
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P.transpose, hP,
        Matrix.one_mul,hQ]
    · intro p
      simpa only [D,Matrix.transpose_mul,Matrix.mul_assoc] using hPd p

/-- Real constant-diagonal specialization of Schur--Horn for a given spectrum. -/
theorem orientation_constant_diagonal {n : ℕ} (ev : Fin n → ℝ) (a : ℝ)
    (ht : (∑ i, ev i) = n*a) :
    ∃ O : Square n, Orthogonal O ∧ ∀ i, orientation ev O i i = a :=
  orthogonal_equalize_diagonal (diagonal ev) a (by simpa using ht)

#print axioms orthogonal_equalize_diagonal
#print axioms orientation_constant_diagonal
end VolumePaper.Model

