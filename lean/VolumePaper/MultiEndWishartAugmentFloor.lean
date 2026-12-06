import VolumePaper.MultiEndGaussianBidiagonalWhitening

namespace VolumePaper.MultiEnd
open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

/-- A tall independent Gaussian augmentation has uniform gain of order
the square root of its excess, with a probability costing only exp(O(r))
in r target directions. -/
theorem gaussian_tall_augmentation_floor {s r : ℕ} {c a : ℝ} (cp : 0<c) (an : 0≤a)
    (gap : a+Real.sqrt r+2*c≤Real.sqrt s) :
    (ENNReal.ofReal (1-Real.exp (-(c^2)/2)))^(2*r)≤standardArray (s+r) r (arrayEnergyFloor (s+r) r a) := by
  apply gaussian_bidiagonal_event s r cp _ (energyFloor_measurable _ _ _) (left_energy_invariant _ _ _) (axis_energy_invariant _ _ _)
  apply staircase_cases
  intro d u hd hlo hup x
  cases r with
  | zero => simp
  | succ r =>
    let z := gaussianStaircase s (r+1) d u *ᵥx
    let E := ∑i,x i^2
    let e := Fin.castLEEmb (show r+1≤s+(r+1) by omega)
    let w := fun i=>z (e i)
    have lower : a*E≤∑i,x i*w i := by
      rw [show (∑i,x i*w i)=(∑i,d i.val*x i^2)+∑i : Fin r,u i.val*x i.castSucc*x i.succ from staircase_pairing _ _ d u x]
      apply bidiagonal_form_floor (fun i=>d i.val) (fun _=>Real.sqrt (r+1:ℕ)+c) (fun i=>u i.val)
        (fun _=>by positivity) (fun i=>hlo i.val (by omega)) _ _ _ x
      · intro i
        have sd := Real.sqrt_le_sqrt (show (s:ℝ)≤(s+(r+1)-i.val:ℕ) by exact_mod_cast (by omega : s≤s+(r+1)-i.val))
        linarith only [gap,sd,hd i.val i.isLt]
      all_goals
        intro i
        apply (hup i.val (by omega)).trans
        apply add_le_add_left
        apply Real.sqrt_le_sqrt
        exact_mod_cast (by omega : (r+1)-1-i.val≤r+1)
    have E0 : 0≤E := sum_nonneg (fun _ _=>sq_nonneg _)
    have CS := sum_mul_sq_le_sq_mul_sq (s:=univ) x w
    have sq := pow_le_pow_left₀ (mul_nonneg an E0) lower 2
    have more : (∑i,w i^2)≤∑i,z i^2 := by
      rw [show (∑i,w i^2)=∑i∈univ.map e,z i^2 by rw [sum_map]]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>sq_nonneg _)
    by_cases pos : 0<E
    · apply le_trans _ more
      apply le_of_mul_le_mul_left (a:=E) _ pos
      change (∑i,x i*w i)^2≤E*∑i,w i^2 at CS
      change E*(a^2*E)≤_
      nlinarith only [sq,CS]
    · have zero : E=0 := le_antisymm (le_of_not_gt pos) E0
      change a^2*E≤_
      rw [zero,mul_zero]
      exact sum_nonneg (fun _ _=>sq_nonneg _)

#print axioms gaussian_tall_augmentation_floor
end VolumePaper.MultiEnd

