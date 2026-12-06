import VolumePaper.BoundaryFull
import VolumePaper.MatchedRayComparison
import VolumePaper.MatchedRayPolynomial
import VolumePaper.PhysicalRidgeTheorem
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Positivity

namespace VolumePaper.MatchedRay
open Polynomial Set Filter Matrix Finset
open VolumePaper.Model
open scoped Topology BigOperators

private theorem elementary_pos {n m : ℕ} (hm : m ≤ n) (a : Fin n → ℝ)
    (h : ∀ i, 0 < a i) : 0 < elementary a m := by
  unfold elementary
  have hs := Finset.powersetCard_nonempty.mpr (show m ≤ (univ : Finset (Fin n)).card by simpa)
  exact Finset.sum_pos (fun s _ => Finset.prod_pos (fun i _ => h i)) hs

theorem mean_positive {k d : ℕ} {t : ℝ} (ht : 0<t) : 0 < (meanPolynomial k d).eval t := by
  let e := Fin.castLEEmb (show d ≤ k+d by omega)
  have hs : (matchedPositions e).card = d := by simp [matchedPositions]
  rw [mean_eval (matchedPositions e) hs rfl]
  exact elementary_pos (by omega) _ (fun i => by split <;> linarith)

theorem mean_derivative_positive {k d : ℕ} (hd : 0<d) {t : ℝ} (ht : 0<t) :
    0 < (meanPolynomial k d).derivative.eval t := by
  let e := Fin.castLEEmb (show d ≤ k+d by omega)
  have hs : (matchedPositions e).card = d := by simp [matchedPositions]
  rw [mean_derivative_eval hd (matchedPositions e) hs rfl]
  exact mul_pos (by positivity) (elementary_pos (by omega) _ (fun i => by split <;> linarith))

theorem matched_y_eq {n k d : ℕ} (hnd : k+d=n) (hd : 0<d) (e : Fin d ↪ Fin n)
    {t : ℝ} (ht : 0<t) :
    y (matchedSpectrum e t) k = (meanPolynomial k d).derivative.eval t / (meanPolynomial k d).eval t := by
  have hs : (matchedPositions e).card = d := by simp [matchedPositions]
  rw [mean_derivative_eval hd _ hs hnd, mean_eval _ hs hnd]
  let a (i : Fin n) := t + if i ∈ matchedPositions e then (1:ℝ) else 0
  have ha (i : Fin n) : a i ≠ 0 := by
    dsimp [a]
    split <;> linarith
  have hprod : (∏ i, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => ha i)
  change y (fun i => (a i)⁻¹) k = (k+1:ℝ)*elementary a (d-1)/elementary a d
  unfold y
  rw [elementary_reciprocal (by omega : k+1≤n) _ ha,
      elementary_reciprocal (by omega : k≤n) _ ha,
      show n-(k+1)=d-1 by omega, show n-k=d by omega,
      mul_div_assoc, div_div_div_cancel_right₀ hprod, ← mul_div_assoc]

noncomputable def pilotPolynomial {n d : ℕ} (U : RMat n d) (J : Finset (Fin n)) : ℝ[X] :=
  VolumePaper.Ridge.pencilPoly ((rows U J).transpose * rows U J)

/-- Exact infimum over the entire positive matched two-level family. -/
theorem matched_ray {n k d : ℕ} (hnd : k+d=n) (hk : 1≤k) (hd : 0<d)
    (e : Fin d ↪ Fin n) :
    sInf {r | ∃ t>0, r = rho (matchedSpectrum e t) k} = B n d / ((d:ℝ)*(k+1)) := by
  let M := (d:ℝ)*(k+1)
  let Z := meanPolynomial k d
  have hM : 0<M := mul_pos (by exact_mod_cast hd) (by positivity)
  have hz : ∀ s>0, differential Z ((k:ℝ)-d+1) s = M*Z.eval s := by
    intro s _
    have H := congrArg (Polynomial.eval s) (mean_polynomial_ode k d)
    simp only [eval_mul, eval_add, eval_X, eval_one, eval_C] at H
    unfold differential
    rw [show ((k:ℝ)-d+1)+1=2+(k:ℝ)-d by ring]
    simpa only [Z, M, add_comm s 1] using H
  have hY (t : ℝ) (ht : 0<t) : 0<y (matchedSpectrum e t) k := by
    rw [matched_y_eq hnd hd e ht]
    exact div_pos (mean_derivative_positive hd ht) (mean_positive ht)
  have pointwise (t : ℝ) (ht : 0<t) :
      B n d / M ≤ rho (matchedSpectrum e t) k := by
    have H (U : RMat n d) (hU : Parseval U) (J : Finset (Fin n)) (hJ : J.card=d) :
        (basisCost U / M) * y (matchedSpectrum e t) k ≤ ridgeCost U J t := by
      let P := pilotPolynomial U J
      have ha : (((k:ℤ)-d+1:ℤ):ℝ) = (k:ℝ)-d+1 := by push_cast; rfl
      have hn' : (n:ℝ) = k+d := by exact_mod_cast hnd.symm
      have bnd : basisCost U ≤ M := by
        have h := VolumePaper.Ridge.basisCost_upper U hU hd (by omega)
        dsimp [M]
        rw [hn', add_sub_cancel_right] at h
        exact h
      have K := wronskian_nonneg P Z ((k:ℤ)-d+1) (basisCost U) M hM bnd
        (fun s hs => mean_positive hs)
        (fun s hs => VolumePaper.Ridge.frameP_derivative_nonneg U hU J hd hs.le)
        (fun s hs => (mean_derivative_positive hd hs).le)
        (by
          intro s hs
          have H := VolumePaper.Ridge.physical_ridge U hU J hJ hd s hs
          unfold differential
          rw [ha, show (k:ℝ)-d+1+1=(n:ℝ)-2*d+2 by linarith]
          exact H.trans_eq (add_comm _ _))
        (by rw [ha]; exact hz) ht
      have hR : ridgeCost U J t = P.derivative.eval t / P.eval t :=
        (VolumePaper.Ridge.frameP_logDerivative U J hJ hd ht).symm
      rw [hR, matched_y_eq hnd hd e ht]
      change (basisCost U/M)*(Z.derivative.eval t/Z.eval t) ≤ P.derivative.eval t/P.eval t
      apply (le_div_iff₀ (VolumePaper.Ridge.frameP_pos U J hJ ht)).2
      rw [← mul_div_assoc, div_mul_eq_mul_div]
      apply (div_le_iff₀ (mean_positive ht)).2
      change (basisCost U/M)*Z.derivative.eval t*P.eval t ≤ P.derivative.eval t*Z.eval t
      calc
        _ = (basisCost U/M)*P.eval t*Z.derivative.eval t := by ring
        _ ≤ Z.eval t * P.derivative.eval t := sub_nonneg.mp K
        _ = _ := mul_comm _ _
    unfold rho
    apply (le_div_iff₀ (hY t ht)).2
    rw [matched_numerator e hnd ht]
    have hframe (U : RMat n d) (hU : Parseval U) :
        (basisCost U/M)*y (matchedSpectrum e t) k ≤ ridgeMinimum U t := by
      unfold ridgeMinimum
      apply le_csInf
      · obtain ⟨J,hJ,_⟩ := ProjectorLimit.parseval_hasBasis U hU
        exact ⟨_,J,hJ,rfl⟩
      · rintro _ ⟨J,hJ,rfl⟩
        exact H U hU J hJ
    have hbd : BddAbove {r | ∃ U : RMat n d, Parseval U ∧ r = ridgeMinimum U t} := by
      refine ⟨B n d, ?_⟩
      rintro _ ⟨U,hU,rfl⟩
      have Hmin := ProjectorLimit.ridgeMinimum_le (ProjectorLimit.parseval_hasBasis U hU) ht
      have hEq : ridgeMinimum U t = ProjectorLimit.ridgeMinimum U t := by
        unfold ridgeMinimum ProjectorLimit.ridgeMinimum ProjectorLimit.costSet
        congr 1
        ext r
        simp [ridgeCost, ProjectorLimit.ridgeCost]
      rw [hEq]
      exact Hmin.trans (le_csSup (ProjectorLimit.basisCost_bddAbove n d) ⟨U,hU,rfl⟩)
    have hbnd (U : RMat n d) (hU : Parseval U) :
        basisCost U ≤ ridgeMaximum n d t * M / y (matchedSpectrum e t) k := by
      have K := (hframe U hU).trans (le_csSup hbd ⟨U,hU,rfl⟩)
      apply (le_div_iff₀ (hY t ht)).2
      apply (div_le_iff₀ hM).mp
      rwa [div_mul_eq_mul_div] at K
    have Hsup : B n d ≤ ridgeMaximum n d t * M / y (matchedSpectrum e t) k := by
      unfold B
      apply csSup_le
      · obtain ⟨U,hU⟩ := ProjectorLimit.exists_parseval (by omega : d≤n)
        exact ⟨_,U,hU,rfl⟩
      · rintro _ ⟨U,hU,rfl⟩
        exact hbnd U hU
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hM).2
    exact (le_div_iff₀ (hY t ht)).1 Hsup
  apply le_antisymm
  · have he : M = ((n-k:ℕ)*(k+1):ℝ) := by
      dsimp [M]; rw [show n-k=d by omega]
    have hlim : Tendsto (fun t => rho (matchedSpectrum e t) k) (𝓝[>] 0) (𝓝 (B n d/M)) := by
      have hd' : n-k=d := by omega
      subst d
      have h := (projector_boundary_full hk (by omega) e).1
      rw [he]
      exact h
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact csInf_le ⟨_, by rintro _ ⟨s,hs,rfl⟩; exact pointwise s hs⟩ ⟨t,ht,rfl⟩
  · apply le_csInf
    · exact ⟨_,1,zero_lt_one,rfl⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact pointwise t ht

end VolumePaper.MatchedRay
