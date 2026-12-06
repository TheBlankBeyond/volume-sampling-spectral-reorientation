import VolumePaper.MultiEndGaussianBidiagonalInduction
import VolumePaper.MultiEndGaussianStaircase

namespace VolumePaper.MultiEnd
open Matrix Finset MeasureTheory ProbabilityTheory VolumePaper.Model
open scoped BigOperators ENNReal

theorem staircase_cases (s r : ℕ) (c : ℝ) (S : Set (RMat (s+r) r))
    (accept : ∀d u : ℕ→ℝ, (∀i<r,Real.sqrt ((s+r-i:ℕ):ℝ)-c≤d i) →
      (∀i,i+1<r → 0≤u i) → (∀i,i+1<r → u i≤Real.sqrt ((r-1-i:ℕ):ℝ)+c) →
      gaussianStaircase s r d u∈S) : bidiagonalCases s c r S := by
  induction r with
  | zero =>
    have hz : gaussianStaircase s 0 0 0=0 := by ext i j; exact j.elim0
    have h := accept 0 0 (fun i h=>by omega) (fun i h=>by omega) (fun i h=>by omega)
    change 0∈S
    rwa [hz] at h
  | succ r ih =>
    intro a ha b hb hu
    apply ih
    intro d u hd hlo hup
    change guardedBlock a (axisColumn r b) (gaussianStaircase s r d u)∈S
    rw [staircase_successor]
    apply accept
    · intro i hi
      cases i with
      | zero => simpa [startSequence,add_assoc] using ha
      | succ i =>
        have e : s+(r+1)-(i+1)=s+r-i := by omega
        simpa [startSequence,e] using hd i (by omega)
    · intro i hi
      cases i with
      | zero => exact hb
      | succ i => exact hlo i (by omega)
    · intro i hi
      cases i with
      | zero => simpa [startSequence] using hu
      | succ i =>
        have e : r+1-1-(i+1)=r-1-i := by omega
        simpa only [startSequence,e] using hup i (by omega)

def arrayEnergyFloor (n r : ℕ) (a : ℝ) : Set (RMat n r) :=
  {A | ∀x : Fin r→ℝ,a^2*(∑i,x i^2) ≤ ∑i,(A*ᵥx) i^2}

theorem energyFloor_measurable (n r : ℕ) (a : ℝ) : MeasurableSet (arrayEnergyFloor n r a) := by
  let S : Set (Fin n → Fin r → ℝ) := {A | ∀x : Fin r→ℝ,a^2*(∑i,x i^2)≤∑i,((A : RMat n r)*ᵥx) i^2}
  have closed : IsClosed S := by
    simp only [S,Set.setOf_forall]
    refine isClosed_iInter (fun x => isClosed_le continuous_const ?_)
    simp only [mulVec,dotProduct]
    fun_prop
  exact closed.measurableSet

theorem orthogonal_sum_sq {r : ℕ} {Q : Square r} (hq : Orthogonal Q) (x : Fin r→ℝ) :
    (∑i,(Q*ᵥx) i^2)=∑i,x i^2 := by
  have sq := dotProduct_transpose_mulVec Q x (Q *ᵥ x)
  rw [mulVec_mulVec,show Qᵀ*Q=1 from hq,one_mulVec] at sq
  simpa only [dotProduct,pow_two] using sq.symm

theorem left_energy_invariant (n r : ℕ) (a : ℝ) : leftInvariant (arrayEnergyFloor n r a) := by
  intro P hp A
  change (∀x : Fin r→ℝ,_≤∑i,((P*A)*ᵥx) i^2) ↔ ∀x : Fin r→ℝ,_≤∑i,(A*ᵥx) i^2
  simp only [←mulVec_mulVec,orthogonal_sum_sq hp]

theorem axis_energy_invariant (n r : ℕ) (a : ℝ) : axisInvariant (arrayEnergyFloor n r a) := by
  intro Q hq _ A
  have qt : Orthogonal Qᵀ := (show (Qᵀ)ᵀ*Qᵀ=1 by rw [transpose_transpose]; exact Matrix.mul_eq_one_comm.mp hq)
  constructor
  · intro h x
    have g := h (Q*ᵥx)
    have cancel : (A*Qᵀ)*Q=A := by rw [Matrix.mul_assoc,show Qᵀ*Q=1 from hq,Matrix.mul_one]
    rw [orthogonal_sum_sq hq,mulVec_mulVec,cancel] at g
    exact g
  · intro h x
    have g := h (Qᵀ*ᵥx)
    rw [orthogonal_sum_sq qt] at g
    simpa only [←mulVec_mulVec] using g

/-- An explicit small-ball lower bound for the least singular value of a
genuine tall Gaussian matrix. It applies with a fixed additive shift at
every dimension, so the leading norm constant tends to one. -/
theorem gaussian_lower_singular_probability {t : ℕ} (tp : 0<t) {c : ℝ} (cp : 0<c)
    (room : 0≤Real.sqrt (t:ℝ)-2*c) :
    (ENNReal.ofReal (1-Real.exp (-(c^2)/2)))^(2*t)≤
      standardArray (4*t) t (arrayEnergyFloor (4*t) t (Real.sqrt t-2*c)) := by
  have size : 4*t=3*t+t := by omega
  rw [size]
  apply gaussian_bidiagonal_event (3*t) t cp _ (energyFloor_measurable _ _ _) (left_energy_invariant _ _ _) (axis_energy_invariant _ _ _)
  apply staircase_cases
  intro d u hd hn hu x
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero tp.ne'
  exact staircase_energy cp.le room d u (fun i hi => by simpa only [size] using hd i hi)
    (fun i hi => hn i (by omega)) (fun i hi => by simpa using hu i (by omega)) x

#print axioms gaussian_lower_singular_probability
end VolumePaper.MultiEnd
