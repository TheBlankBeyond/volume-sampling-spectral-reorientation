import VolumePaper.FixedEndInverseWalshBounds

namespace VolumePaper.FixedEnd
open Finset
open scoped BigOperators Classical
noncomputable section

/-- Summation by parts propagates an affine lower bound on every prefix to
all nonnegative descending weights, charging the offset only to the largest
weight. The weights are extended to zero at N. -/
theorem inverse_weighted_prefix_lower (N : ℕ) (w u : ℕ → ℝ) (C f : ℝ)
    (hdec : ∀ j,j<N → w (j+1)≤w j) (wN : w N=0)
    (hprefix : ∀ j,j≤N → -C-f*(j:ℝ)≤∑ i∈range j,u i) :
    -C*w 0-f*(∑ i∈range N,w i)≤∑ i∈range N,w i*u i := by
  let P j := C+∑ i∈range j,(u i+f)
  have P0 (j) (h : j≤N) : 0≤P j := by
    have e := hprefix j h
    simp only [P,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    linarith only [e]
  have aux (j) (hj : j≤N) : w j*P j≤C*w 0+∑ i∈range j,w i*(u i+f) := by
    induction j with
    | zero => simp [P,mul_comm]
    | succ j ih =>
      have prev := ih (by omega)
      have step := mul_le_mul_of_nonneg_right (hdec j (by omega)) (P0 (j+1) hj)
      apply step.trans
      have eq : P (j+1)=P j+(u j+f) := by simp [P,sum_range_succ,add_assoc]
      rw [eq,mul_add,sum_range_succ]
      linarith only [prev]
  have res := aux N le_rfl
  rw [wN,zero_mul] at res
  simp_rw [mul_add,sum_add_distrib,←sum_mul] at res
  linarith only [res]

end
end VolumePaper.FixedEnd

