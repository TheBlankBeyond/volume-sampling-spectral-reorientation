import VolumePaper.FixedEndPureTransfer
import VolumePaper.FixedEndTrialScale

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model
open scoped BigOperators Topology Classical
noncomputable section

/-- In the small-tail branch, finite positive direct trials approach a
ratio no larger than x divided by the pure retained mean. This is the
one-sided physical conclusion needed by the unrestricted comparison. -/
theorem small_tail_trial {n r k : ℕ} (kr : k<r) (hk : k≤n)
    (size : (r+1).choose 2≤n) (e : Fin r ↪ Fin n) (v : Fin n → ℝ) (hv : ∀ j,0<v j)
    (ε : ℝ) (hε : 0<ε) :
    ∃ s : ℝ,0<s ∧ directTrialAt (v ∘ e) s k<x v k/y (v ∘ e) k+ε := by
  let a := v ∘ e
  have ha j : 0<a j := hv (e j)
  obtain ⟨B,b0,cap⟩ := uniform_pure_head_transfer (by omega : 0<r) hk size e v hv
  let S (t : ℕ) := 1/((t:ℝ)+1)
  have room (t : ℕ) : 0<S t := by dsimp [S]; positivity
  have st : Tendsto S atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have dlim j : Tendsto (fun t => trialCoefficientAt a (S t) j) atTop (𝓝 (trialCoefficientAt a 0 j)) :=
    (trial_coefficient_continuous a j).continuousAt.tendsto.comp st
  have d0 : ∀ j,j≤r → trialCoefficientAt a 0 j=elementary a j := fun j hj => trial_coefficient_at_zero _ hj
  have ed j (hj : j≤r) : 0<elementary a j := universal_elementary_positive hj a ha
  have l0 := (tendsto_const_nhds (x:=x v k)).add (st.mul_const (1+B))
  have l := (l0.mul (dlim k)).div ((tendsto_const_nhds (x:=(k:ℝ)+1)).mul (dlim (k+1)))
    (mul_ne_zero (by positivity) (by rw [d0 _ kr]; exact (ed _ kr).ne'))
  have eq : (x v k+0*(1+B))*trialCoefficientAt a 0 k/(((k:ℝ)+1)*trialCoefficientAt a 0 (k+1))=
      x v k/y a k := by
    rw [d0 _ kr.le,d0 _ kr,y]
    field_simp [(ed _ kr.le).ne',(ed _ kr).ne']
    ring
  rw [eq] at l
  obtain ⟨t,ht⟩ := (l.eventually_lt_const (lt_add_of_pos_right _ hε)).exists
  refine ⟨S t,room t,lt_of_le_of_lt ?_ ht⟩
  dsimp only [directTrialAt]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by positivity) (trial_coefficient_positive a ha _ (room t) _).le)
  apply mul_le_mul_of_nonneg_right _ (trial_coefficient_positive a ha _ (room t) _).le
  have loss := cap (S t) (room t)
  change S t*(1+(extendedDesign k (S t • (diagonal a)⁻¹)).toReal)≤x v k+S t*(1+B)
  change S t*(extendedDesign k (S t • (diagonal a)⁻¹)).toReal≤x v k+S t*B at loss
  linarith only [loss]

end
end VolumePaper.FixedEnd
