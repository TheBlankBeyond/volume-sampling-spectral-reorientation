import VolumePaper.FixedEndPairFrameClusters
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace VolumePaper.FixedEnd.PairLocal
open Real Finset
open scoped Real BigOperators
noncomputable section

def idealHeading : Fin 3→ℝ := ![0,2*π/3,4*π/3]

private theorem ideal_step (g : Fin 3) :
    idealHeading (g+1)-idealHeading g=2*π/3 ∨ idealHeading (g+1)-idealHeading g=2*π/3-2*π := by
  fin_cases g
  · left; change 2*π/3-0=2*π/3; ring
  · left; change 4*π/3-2*π/3=2*π/3; ring
  · right; change 0-4*π/3=2*π/3-2*π; ring

theorem ideal_trig (g : Fin 3) :
    sin (idealHeading (g+1)-idealHeading g)=Real.sqrt 3/2 ∧ cos (idealHeading (g+1)-idealHeading g)=-(1/2) := by
  have h₁ : sin (2*π/3)=Real.sqrt 3/2 := by rw [show 2*π/3=π-π/3 by ring,Real.sin_pi_sub,Real.sin_pi_div_three]
  have h₂ : cos (2*π/3)=-(1/2) := by rw [show 2*π/3=π-π/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]
  rcases ideal_step g with h|h <;> simp [h,h₁,h₂]

/-- Concrete sine and cosine margins for a group assignment close to a
regular triangle, allowing the first direction to be lifted across zero. -/
theorem ideal_cross_band (g : Fin 3) {a b E : ℝ} (Esmall : E≤1/100)
    (av : |a-idealHeading g|≤E) (bv : |b-idealHeading (g+1)|≤E) :
    3/4≤sin (b-a) ∧ cos (b-a)≤0 := by
  have d : |(b-a)-(idealHeading (g+1)-idealHeading g)|≤2*E :=
    abs_le.mpr ⟨by linarith only [(abs_le.mp bv).1,(abs_le.mp av).2],by linarith only [(abs_le.mp bv).2,(abs_le.mp av).1]⟩
  have s := (Real.abs_sin_sub_sin_le (b-a) (idealHeading (g+1)-idealHeading g)).trans d
  have c := (Real.abs_cos_sub_cos_le (b-a) (idealHeading (g+1)-idealHeading g)).trans d
  rw [(ideal_trig g).1] at s
  rw [(ideal_trig g).2] at c
  have r : (8/5:ℝ)≤Real.sqrt 3 := by
    exact (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  exact ⟨by linarith only [(abs_le.mp s).1,Esmall,r],by linarith only [(abs_le.mp c).2,Esmall]⟩

theorem midpoint_ideal_band (g : Fin 3) {a b h l E : ℝ} (small : E≤1/100)
    (A : |a-idealHeading g|≤E) (B : |b-idealHeading g|≤E)
    (H : |h-idealHeading (g+1)|≤E) (L : |l-idealHeading (g+2)|≤E) :
    3/4≤sin (h-(a+b)/2) ∧ sin (l-(a+b)/2)≤-(3/4) := by
  have m : |(a+b)/2-idealHeading g|≤E :=
    abs_le.mpr ⟨by linarith only [(abs_le.mp A).1,(abs_le.mp B).1],by linarith only [(abs_le.mp A).2,(abs_le.mp B).2]⟩
  have cyc : g+2+1=g := by fin_cases g <;> decide
  have neg := (ideal_cross_band (g+2) small L (cyc.symm ▸ m)).1
  rw [show (a+b)/2-l=-(l-(a+b)/2) by ring,Real.sin_neg] at neg
  exact ⟨(ideal_cross_band g small m H).1,by linarith only [neg]⟩

end
end VolumePaper.FixedEnd.PairLocal

