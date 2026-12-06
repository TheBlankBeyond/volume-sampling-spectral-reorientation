import VolumePaper.MultiEndGaussianBidiagonalExactLaw
import VolumePaper.MultiEndWishartBidiagonalInverse

namespace VolumePaper.MultiEnd
open Real Finset Matrix MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators ENNReal NNReal

def rectangularChiStair (s r : ℕ) (d u : Fin r→ℝ) : RMat (s+r) r := fun i j=>
  (if i.val=j.val then d j else 0)+
  (if h : i.val+1=j.val then u ⟨i.val,by omega⟩ else 0)

theorem rectangular_chi_stair_step (s r : ℕ) (a b : ℝ) (d u : Fin r→ℝ) :
    rectangularChiStair s (r+1) (Fin.cons a d) (Fin.cons b u)=
      guardedBlock a (axisColumn r b) (rectangularChiStair s r d u) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [rectangularChiStair,guardedBlock]
    · simp [rectangularChiStair,guardedBlock,axisColumn]
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp [rectangularChiStair,guardedBlock]
    · simp [rectangularChiStair,guardedBlock,Fin.cons_succ]
      split_ifs with h
      · change Fin.cons (α:=fun _=>ℝ) b u (Fin.succ (⟨i.val,by omega⟩ : Fin r))=u _
        rw [Fin.cons_succ]
      · rfl

noncomputable def independentChiIntegral (s : ℕ) : (r : ℕ) →
    ((Fin r→ℝ)→(Fin r→ℝ)→ℝ≥0∞) → ℝ≥0∞
  | 0,F => F (fun i=>i.elim0) (fun i=>i.elim0)
  | r+1,F => ∫⁻v,∫⁻b,independentChiIntegral s r
      (fun d u=>F (Fin.cons (basisRadius v) d) (Fin.cons (basisRadius b) u))
      ∂(standardCoordinates r) ∂(standardCoordinates (s+r+1))

theorem chi_event_as_independent_integral (s r : ℕ) (S : Set (RMat (s+r) r)) :
    chiBidiagonalProbability s r S=independentChiIntegral s r
      (fun d u => S.indicator (fun _=>1) (rectangularChiStair s r d u)) := by
  induction r with
  | zero =>
    have base (d u : Fin 0→ℝ) : rectangularChiStair s 0 d u=0 := by
      ext _ j
      exact j.elim0
    simp only [chiBidiagonalProbability,independentChiIntegral,base,Measure.dirac_apply]
    rfl
  | succ r ih =>
    rw [chiBidiagonalProbability,independentChiIntegral]
    refine lintegral_congr (fun v=>lintegral_congr (fun b=>?_))
    rw [ih]
    congr 1
    funext d u
    rw [rectangular_chi_stair_step]
    rfl

theorem independent_chi_integral_mono {s r : ℕ}
    {F G : (Fin r→ℝ)→(Fin r→ℝ)→ℝ≥0∞}
    (le : ∀d u,F d u≤G d u) : independentChiIntegral s r F ≤ independentChiIntegral s r G := by
  induction r with
  | zero => exact le _ _
  | succ r ih =>
    exact lintegral_mono (fun v=>lintegral_mono (fun b=>ih (fun d u=>le _ _)))

theorem independent_chi_integral_const_mul (s r : ℕ) (c : ℝ≥0) (F : (Fin r→ℝ)→(Fin r→ℝ)→ℝ≥0∞) :
    independentChiIntegral s r (fun d u=>c*F d u)=c*independentChiIntegral s r F := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [independentChiIntegral]
    simp_rw [ih,lintegral_const_mul' _ _ ENNReal.coe_ne_top]

#print axioms chi_event_as_independent_integral
end VolumePaper.MultiEnd




