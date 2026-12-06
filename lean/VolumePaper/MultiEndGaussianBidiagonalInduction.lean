import VolumePaper.MultiEndGaussianBidiagonalLaw

namespace VolumePaper.MultiEnd
open Matrix Finset MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators ENNReal

/-- Each recursion removes a diagonal radius and the following
superdiagonal radius. The bottom rectangular excess stays fixed. -/
def bidiagonalCases (s : ℕ) (c : ℝ) : (r : ℕ) → Set (RMat (s+r) r) → Prop
  | 0,S => 0∈S
  | r+1,S => ∀ d : ℝ, Real.sqrt (s+r+1:ℕ)-c≤d → ∀ u : ℝ, 0≤u → u≤Real.sqrt r+c →
      bidiagonalCases s c r (guardedBlock d (axisColumn r u) ⁻¹' S)

/-- A one-sided band for every independent Gaussian radius gives a
probability lower bound for every left-orthogonal and first-axis-right-
orthogonal invariant measurable test which contains its bidiagonal core. -/
theorem gaussian_bidiagonal_event (s r : ℕ) {c : ℝ} (cp : 0<c) (S : Set (RMat (s+r) r))
    (ms : MeasurableSet S) (left : leftInvariant S) (right : axisInvariant S) (core : bidiagonalCases s c r S) :
    (ENNReal.ofReal (1-Real.exp (-(c^2)/2)))^(2*r) ≤ standardArray (s+r) r S := by
  classical
  let p := ENNReal.ofReal (1-Real.exp (-(c^2)/2))
  induction r with
  | zero =>
    have eq : S=Set.univ := by
      apply Set.eq_univ_of_forall
      intro A
      have az : A=0 := by ext i j; exact j.elim0
      simpa [az] using (show (0 : RMat (s+0) 0)∈S from core)
    simp [eq]
  | succ r ih =>
    let D := Set.Ici (Real.sqrt (s+r+1:ℕ)-c)
    let U := Set.Icc 0 (Real.sqrt r+c)
    have prob {k : ℕ} {T : Set (Fin k→ℝ)} (h : 1-Real.exp (-(c^2)/2)≤(standardCoordinates k).real T) :
        p≤standardCoordinates k T := by
      simpa [p,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal h
    have dp : p≤standardCoordinates (s+r+1) (basisRadius ⁻¹' D) :=
      prob (gaussian_radius_band (s+r+1) cp).1
    have up : p≤standardCoordinates r (basisRadius ⁻¹' U) := by
      have eq : basisRadius ⁻¹' U={v : Fin r→ℝ | basisRadius v≤Real.sqrt r+c} := by
        ext v
        exact ⟨fun h => h.2,fun h => ⟨Real.sqrt_nonneg _,h⟩⟩
      rw [eq]
      exact prob (gaussian_radius_band r cp).2
    have step := bidiagonal_step_law ms left right D U measurableSet_Ici measurableSet_Icc dp up
      (z:=p^(2*r)) (fun d hd u hu => ?_)
    · change p^(2*(r+1))≤_
      rw [show 2*(r+1)=2+(2*r) by omega,pow_add,pow_two,mul_assoc]
      exact step
    · let e := guardedBlock (n:=s+r) d (axisColumn r u)
      apply ih (e ⁻¹' S) ((measurable_guarded _ _) ms)
      · intro P hp A
        change guardedBlock d (axisColumn r u) (P*A)∈S ↔ guardedBlock d (axisColumn r u) A∈S
        rw [←guarded_left]
        exact left _ (lift_orthogonal hp) _
      · intro Q hq fix A
        change guardedBlock d (axisColumn r u) (A*Qᵀ)∈S ↔ guardedBlock d (axisColumn r u) A∈S
        nth_rw 1 [←fix u]
        rw [←guarded_right]
        exact right _ (lift_orthogonal hq) (lift_fixes_axis Q) _
      · exact core d hd u hu.1 hu.2

#print axioms gaussian_bidiagonal_event
end VolumePaper.MultiEnd
