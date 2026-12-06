import VolumePaper.FixedEndPairFramePhases
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace VolumePaper.FixedEnd.PairLocal
open Real Finset
open scoped Real BigOperators
noncomputable section

/-- The directed separation of any two original rows in adjacent lifted
arcs stays within the same upper bound as their geodesic distance. -/
theorem directed_arc_gap (e R A B x y : ℝ) (ep : 0≤e) (Rp : 0≤R) (small : 8*e<2*π/3)
    (cap : R≤3*e) (seeds : 2*π/3-2*e≤B-A ∧ B-A≤2*π/3+e)
    (xR : |x-A|≤R) (yR : |y-B|≤R) (pair : cos (2*π/3+e)≤cos (y-x)) :
    2*π/3-(2*e+2*R)≤y-x ∧ y-x≤2*π/3+e := by
  obtain ⟨x₁,x₂⟩ := abs_le.mp xR
  obtain ⟨y₁,y₂⟩ := abs_le.mp yR
  have lo : 2*π/3-(2*e+2*R)≤y-x := by linarith only [x₂,y₁,seeds.1]
  have hi : y-x<2*π-(2*π/3+e) := by linarith only [x₁,y₂,seeds.2,cap,small]
  have Tp : 2*π/3+e≤π := by linarith only [small,Real.pi_pos]
  have T0 : 0≤2*π/3+e := by positivity
  refine ⟨lo,?_⟩
  by_contra! bad
  by_cases h : y-x≤π
  · exact (not_lt_of_ge pair) (Real.strictAntiOn_cos ⟨T0,Tp⟩ ⟨T0.trans bad.le,h⟩ bad)
  · have rev : 2*π/3+e<2*π-(y-x) := by linarith only [hi]
    have q := Real.strictAntiOn_cos ⟨T0,Tp⟩ ⟨T0.trans rev.le,show 2*π-(y-x)≤π by linarith only [le_of_not_ge h]⟩ rev
    rw [Real.cos_two_pi_sub] at q
    exact (not_lt_of_ge pair) q

/-- The same directed band applies to the within-group midpoint used
in the tangent identity. Both extreme directions are original rows. -/
theorem directed_midpoint_gap {a b h L U : ℝ} (ha : L≤h-a ∧ h-a≤U) (hb : L≤h-b ∧ h-b≤U) :
    L≤h-(a+b)/2 ∧ h-(a+b)/2≤U :=
  ⟨by linarith only [ha.1,hb.1],by linarith only [ha.2,hb.2]⟩

/-- A directed band in the upper semicircle has sine bounded below
by the smaller of the two endpoint sines. -/
theorem sine_arc_floor {L U x σ : ℝ} (L0 : 0≤L) (Uπ : U≤π) (lx : L≤x) (xu : x≤U)
    (sL : σ≤sin L) (sU : σ≤sin U) : σ≤sin x := by
  by_cases lo : x≤π/2
  · exact sL.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [L0,Real.pi_pos]) lo lx)
  · rw [←Real.sin_pi_sub x]
    rw [←Real.sin_pi_sub U] at sU
    exact sU.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Uπ,Real.pi_pos])
      (by linarith only [le_of_not_ge lo]) (by linarith only [xu]))

/-- A directed band lower endpoint controls every physical cross
cosine deficit, used for the ordinary cross-slack sum. -/
theorem cosine_gap_floor {L U x : ℝ} (L0 : 0≤L) (Uπ : U≤π) (lx : L≤x) (xu : x≤U) :
    1-cos L≤1-cos x :=
  sub_le_sub_left (Real.cos_le_cos_of_nonneg_of_le_pi L0 (xu.trans Uπ) lx) 1

/-- Original cluster means supply the exact weighted determinant of their
directions. No phase choice for averaged directions is needed. -/
theorem mean_direction_wedge {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p θ : ι→ℝ) (q ψ : κ→ℝ) :
    (∑i,p i*cos (θ i))*(∑j,q j*sin (ψ j))-(∑i,p i*sin (θ i))*(∑j,q j*cos (ψ j))=
    ∑i,∑j,p i*q j*sin (ψ j-θ i) := by
  simp_rw [Real.sin_sub,show ∀i j,p i*q j*(sin (ψ j)*cos (θ i)-cos (ψ j)*sin (θ i))=
    (p i*cos (θ i))*(q j*sin (ψ j))-(p i*sin (θ i))*(q j*cos (ψ j)) by intro i j; ring,
    sum_sub_distrib,←mul_sum,←sum_mul]

theorem mean_sine_band {ι κ : Type*} [Fintype ι] [Fintype κ] (p θ : ι→ℝ) (q ψ : κ→ℝ)
    (p1 : ∑i,p i=1) (q1 : ∑j,q j=1) (p0 : ∀i,0≤p i) (q0 : ∀j,0≤q j)
    (σ : ℝ) (lower : ∀i j,σ≤sin (ψ j-θ i)) :
    σ≤(∑i,p i*cos (θ i))*(∑j,q j*sin (ψ j))-(∑i,p i*sin (θ i))*(∑j,q j*cos (ψ j)) ∧
    (∑i,p i*cos (θ i))*(∑j,q j*sin (ψ j))-(∑i,p i*sin (θ i))*(∑j,q j*cos (ψ j))≤1 := by
  rw [mean_direction_wedge]
  have avg (a : ℝ) : (∑i,∑j,p i*q j*a)=a := by
    simp_rw [←sum_mul,←mul_sum,q1,mul_one]
    rw [p1,one_mul]
  constructor
  · calc
      _ = ∑i,∑j,p i*q j*σ := (avg σ).symm
      _ ≤ _ := sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (lower i j) (mul_nonneg (p0 i) (q0 j))))
  · calc
      _ ≤ ∑i,∑j,p i*q j*1 := sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (Real.sin_le_one _) (mul_nonneg (p0 i) (q0 j))))
      _ = _ := avg 1

end
end VolumePaper.FixedEnd.PairLocal

