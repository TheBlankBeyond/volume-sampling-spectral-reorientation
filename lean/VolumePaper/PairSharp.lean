import VolumePaper.MatchedOrbit
import VolumePaper.ProjectorLimit
import VolumePaper.Planar
import VolumePaper.Triangle
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

namespace VolumePaper.PairSharp
open VolumePaper.Model Matrix Finset
open scoped BigOperators
noncomputable section

def F (n : ℕ) (t : ℝ) : ℝ :=
  (2*(n:ℝ)^2*t+4*n)/((n:ℝ)^2*t^2+4*n*t+3)

def rowCost {n : ℕ} (U : RMat n 2) (i j : Fin n) (t : ℝ) : ℝ :=
  let r := VolumePlanar.lev (U · 0) (U · 1)
  let w := VolumePlanar.minor (U · 0) (U · 1)
  (2*t+r i+r j)/(t^2+t*(r i+r j)+w i j)

def pairEquiv {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    Fin 2 ≃ ↥({i,j} : Finset (Fin n)) where
  toFun a := if a = 0 then ⟨i, by simp⟩ else ⟨j, by simp⟩
  invFun a := if a.val = i then 0 else 1
  left_inv a := by fin_cases a <;> simp [Ne.symm h]
  right_inv a := by
    apply Subtype.ext
    rcases mem_insert.mp a.property with ha | ha
    · simp [ha]
    · have ha' := mem_singleton.mp ha
      simp [ha',Ne.symm h]

/-- Reindex the physical two-label principal block before evaluating its inverse. -/
theorem ridge_pair {n : ℕ} (U : RMat n 2) (i j : Fin n) (h : i ≠ j) (t : ℝ) :
    ridgeCost U {i,j} t = rowCost U i j t := by
  classical
  let J : Finset (Fin n) := {i,j}
  let e := pairEquiv i j h
  let A := t • (1 : Matrix J J ℝ) + gram U J
  let M := A.submatrix e e
  have htr : (A⁻¹).trace = (M⁻¹).trace := by
    rw [show M = A.submatrix e e by rfl, inv_submatrix_equiv]
    exact (e.sum_comp (fun a : J => A⁻¹ a a)).symm
  have e0 : (e 0).val = i := by simp [e,pairEquiv]
  have e1 : (e 1).val = j := by simp [e,pairEquiv]
  have entry (k l : Fin 2) : M k l =
      (if k=l then t else 0) + U (e k).val 0 * U (e l).val 0 +
      U (e k).val 1 * U (e l).val 1 := by
    by_cases hkl : k=l <;> simp [M,A,gram,rows,Matrix.mul_apply,
      Fin.sum_univ_two,e.injective.eq_iff,hkl,add_assoc]
  change (A⁻¹).trace = _
  rw [htr,Matrix.inv_def, trace_smul, Matrix.adjugate_fin_two, trace_fin_two_of,
    Matrix.det_fin_two]
  simp [entry,e0,e1,rowCost,VolumePlanar.lev,VolumePlanar.minor,Ring.inverse_eq_inv',
    div_eq_mul_inv]
  ring_nf

theorem gram_entries {n : ℕ} {U : RMat n 2} (hU : Parseval U) (a b : Fin 2) :
    VolumePlanar.inner (U · a) (U · b) = if a=b then 1 else 0 := by
  simpa [VolumePlanar.inner, Matrix.mul_apply,Matrix.one_apply] using
    congrArg (fun A : Square 2 => A a b) hU

private theorem cost_set_finite {n : ℕ} (U : RMat n 2) (t : ℝ) :
    {r | ∃ J : Finset (Fin n), J.card = 2 ∧ r = ridgeCost U J t}.Finite :=
  (Set.finite_range (fun J : Finset (Fin n) => ridgeCost U J t)).subset
    (by rintro _ ⟨J,_,rfl⟩; exact ⟨J,rfl⟩)

theorem minimum_le_pair {n : ℕ} (U : RMat n 2) (i j : Fin n) (h : i ≠ j) (t : ℝ) :
    ridgeMinimum U t ≤ rowCost U i j t := by
  rw [← ridge_pair U i j h]
  apply csInf_le (cost_set_finite U t).bddBelow
  exact ⟨{i,j},by simp [h],rfl⟩

theorem minimum_upper {n : ℕ} (hn : 0 < n) (U : RMat n 2) (hU : Parseval U)
    {t : ℝ} (ht : 0 < t) : ridgeMinimum U t ≤ F n t := by
  obtain ⟨i,j,hij,hcost⟩ := VolumePlanar.finite_pair hn (U · 0) (U · 1)
    (by simpa using gram_entries hU 0 0) (by simpa using gram_entries hU 1 1)
    (by simpa using gram_entries hU 0 1) t ht
  exact (minimum_le_pair U i j hij t).trans hcost

theorem maximum_upper {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    ridgeMaximum n 2 t ≤ F n t := by
  obtain ⟨U,hU⟩ := ProjectorLimit.exists_parseval hn
  unfold ridgeMaximum
  refine csSup_le ?_ ?_
  · exact ⟨_,U,hU,rfl⟩
  rintro _ ⟨V,hV,rfl⟩
  exact minimum_upper (by omega) V hV ht

theorem lower_of_frame {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t)
    (U : RMat n 2) (hU : Parseval U) (v : ℝ)
    (h : ∀ i j, i ≠ j → v ≤ rowCost U i j t) : v ≤ ridgeMaximum n 2 t := by
  have hb : BddAbove {r | ∃ V : RMat n 2, Parseval V ∧ r = ridgeMinimum V t} :=
    ⟨F n t, by rintro _ ⟨V,hV,rfl⟩; exact minimum_upper (by omega) V hV ht⟩
  apply le_trans _ (le_csSup hb ⟨U,hU,rfl⟩)
  obtain ⟨J,hJ,_⟩ := ProjectorLimit.parseval_hasBasis U hU
  change v ≤ ridgeMinimum U t
  unfold ridgeMinimum
  refine le_csInf ?_ ?_
  · exact ⟨_,J,hJ,rfl⟩
  rintro _ ⟨I,hI,rfl⟩
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hI
  rw [ridge_pair U i j hij]
  exact h i j hij

theorem exact_multiple_three (q : ℕ) (hq : 0 < q) {t : ℝ} (ht : 0 < t) :
    ridgeMaximum (3*q) 2 t = F (3*q) t := by
  apply le_antisymm (maximum_upper (by omega) ht)
  obtain ⟨u,v,hu,hv,huv,h⟩ := VolumeTriangle.triangle q hq t ht
  let e := (@finProdFinEquiv 3 q).symm
  let U : RMat (3*q) 2 := fun i k => if k=0 then u (e i) else v (e i)
  have eSum (f : Fin 3 × Fin q → ℝ) : ∑ i, f (e i) = ∑ a, f a := e.sum_comp f
  have hU : Parseval U := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [U, Matrix.mul_apply]
    all_goals first
      | exact (eSum (fun a => u a*u a)).trans hu
      | exact (eSum (fun a => v a*v a)).trans hv
      | exact (eSum (fun a => u a*v a)).trans huv
      | simpa only [mul_comm] using (eSum (fun a => u a*v a)).trans huv
  apply lower_of_frame (by omega) ht U hU
  intro i j _
  simpa [F,U,rowCost,VolumePlanar.lev,VolumePlanar.minor] using h (e i) (e j)

/-- Exact protected numerator, with the orientation supremum and labeled subsets
from the manuscript. -/
theorem omission_exact (q : ℕ) (hq : 0 < q) (e : Fin 2 ↪ Fin (3*q))
    {t : ℝ} (ht : 0 < t) : x (matchedSpectrum e t) (3*q-2) = F (3*q) t := by
  rw [matched_numerator e (by omega) ht, exact_multiple_three q hq ht]

end
end VolumePaper.PairSharp
