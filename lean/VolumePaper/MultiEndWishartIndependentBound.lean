import VolumePaper.MultiEndWishartIndependentRadii
import VolumePaper.MultiEndWishartRealLogMgf

namespace VolumePaper.MultiEnd
open Real Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

theorem basis_radius_positive_ae {d : ℕ} (dp : 0<d) : ∀ᵐ x ∂standardCoordinates d,0<basisRadius x := by
  let i : Fin d := ⟨0,dp⟩
  letI : NoAtoms (gaussianReal 0 1) := noAtoms_gaussianReal one_ne_zero
  have h : ∀ᵐx∂standardCoordinates d,x i≠0 := Measure.ae_eval_ne (fun _ : Fin d=>gaussianReal 0 1) i 0
  filter_upwards [h] with x hx
  apply Real.sqrt_pos.mpr
  exact (sq_pos_of_ne_zero hx).trans_le (single_le_sum (fun j _=>sq_nonneg (x j)) (mem_univ i))

theorem independent_chi_mono_ae {s r : ℕ} {F G : (Fin r→ℝ)→(Fin r→ℝ)→ℝ≥0∞}
    (h : ∀d u,(∀i,0<d i)→(∀i,i.val+1<r→0<u i)→F d u≤G d u) :
    independentChiIntegral s r F ≤ independentChiIntegral s r G := by
  induction r with
  | zero => exact h _ _ (fun i=>i.elim0) (fun i=>i.elim0)
  | succ r ih =>
    apply lintegral_mono_ae
    filter_upwards [basis_radius_positive_ae (show 0<s+r+1 by omega)] with v hv
    have off : ∀ᵐ b ∂standardCoordinates r,0<r→0<basisRadius b := by
      by_cases rp : 0<r
      · filter_upwards [basis_radius_positive_ae rp] with b h
        exact fun _=>h
      · exact ae_of_all _ (fun _ hr=>False.elim (rp hr))
    apply lintegral_mono_ae
    filter_upwards [off] with b hb
    apply ih
    intro d u hd hu
    apply h
    · intro i
      exact Fin.cases hv (fun j=>hd j) i
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · intro h0
        exact hb (by omega)
      · intro h0
        exact hu j (by simpa using h0)

theorem independent_chi_product_bound (s r : ℕ) (F G : Fin r→ℝ→ℝ≥0)
    (D U : Fin r→ℝ≥0)
    (diag : ∀i, (∫⁻v, (F i (basisRadius v) : ℝ≥0∞) ∂standardCoordinates (s+r-i.val))≤D i)
    (sup : ∀i, (∫⁻v, (G i (basisRadius v) : ℝ≥0∞) ∂standardCoordinates (r-(i.val+1)))≤U i) :
    independentChiIntegral s r (fun d u=>∏i,((F i (d i)*G i (u i) : ℝ≥0) : ℝ≥0∞))≤
      (∏i,((D i*U i : ℝ≥0) : ℝ≥0∞)) := by
  induction r with
  | zero => simp [independentChiIntegral]
  | succ r ih =>
    have step := ih (fun i=>F i.succ) (fun i=>G i.succ) (fun i=>D i.succ) (fun i=>U i.succ)
      (fun i=>by have h := diag i.succ; rwa [show s+(r+1)-i.succ.val=s+r-i.val by simp; omega] at h)
      (fun i=>by have h := sup i.succ; rwa [show r+1-(i.succ.val+1)=r-(i.val+1) by simp] at h)
    let Z : ℝ≥0 := ∏i : Fin r,D i.succ*U i.succ
    have inner (v : Fin (s+r+1)→ℝ) (b : Fin r→ℝ) :
        independentChiIntegral s r (fun d u=>
          ∏i : Fin (r+1),((F i (Fin.cons (α:=fun _=>ℝ) (basisRadius v) d i)*
            G i (Fin.cons (α:=fun _=>ℝ) (basisRadius b) u i) : ℝ≥0) : ℝ≥0∞))
        ≤ (F 0 (basisRadius v) : ℝ≥0∞)*((G 0 (basisRadius b) : ℝ≥0∞)*Z) := by
      simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
      rw [independent_chi_integral_const_mul]
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_left' (mul_le_mul_left' (by simpa [Z] using step) _) _
    change (∫⁻v,∫⁻b,_ ∂standardCoordinates r ∂standardCoordinates (s+r+1))≤_
    calc
      _ ≤ ∫⁻v,∫⁻b,(F 0 (basisRadius v) : ℝ≥0∞)*((G 0 (basisRadius b) : ℝ≥0∞)*Z)
          ∂standardCoordinates r ∂standardCoordinates (s+r+1) :=
        lintegral_mono (fun v=>lintegral_mono (inner v))
      _ ≤ (D 0 : ℝ≥0∞)*((U 0 : ℝ≥0∞)*Z) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,lintegral_mul_const' _ _ ENNReal.coe_ne_top]
        have f0 := diag 0
        have g0 := sup 0
        change (∫⁻v,(F 0 (basisRadius v) : ℝ≥0∞) ∂standardCoordinates (s+r+1))≤D 0 at f0
        rw [show (r+1)-((0 : Fin (r+1)).val+1)=r by simp] at g0
        have offBound : (∫⁻v,(G 0 (basisRadius v) : ℝ≥0∞) ∂standardCoordinates r)*Z≤U 0*Z :=
          mul_le_mul_right' g0 _
        calc
          _ ≤ ∫⁻v,(F 0 (basisRadius v) : ℝ≥0∞)*(U 0*Z) ∂standardCoordinates (s+r+1) :=
            lintegral_mono (fun v=>mul_le_mul_left' offBound _)
          _ ≤ _ := by
            rw [lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)]
            exact mul_le_mul_right' f0 _
      _ = _ := by simp [Fin.prod_univ_succ,Z,mul_assoc]

#print axioms independent_chi_product_bound
end VolumePaper.MultiEnd



