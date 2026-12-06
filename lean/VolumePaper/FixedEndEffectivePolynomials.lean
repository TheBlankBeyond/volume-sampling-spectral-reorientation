import VolumePaper.FixedEndEffectiveSearch
import Mathlib.Algebra.MvPolynomial.Eval

namespace VolumePaper.FixedEnd
open Matrix Finset MvPolynomial VolumePaper.Model VolumePaper.Design
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false

/-- The same finite signature is used for ordinary laws and finite frames.
The real parameter matrix is the direct precision or inverse signal factor. -/
inductive TrialVariable (n r : ℕ)
  | threshold
  | ridge
  | parameter (i j : Fin r)
  | row (i : Fin n) (j : Fin r)
  | probability (i : Fin n)
  deriving DecidableEq, Fintype

abbrev TrialPolynomial (n r : ℕ) := MvPolynomial (TrialVariable n r) ℤ

def trialEnvironment {n r : ℕ} (t s : ℝ) (P : Square r) (V : RMat n r)
    (p : Fin n → ℝ) : TrialVariable n r → ℝ
  | .threshold => t
  | .ridge => s
  | .parameter i j => P i j
  | .row i j => V i j
  | .probability i => p i

def trialEvaluation {n r : ℕ} (t s : ℝ) (P : Square r) (V : RMat n r) (p : Fin n → ℝ) :
    TrialPolynomial n r →+* ℝ := eval₂Hom (Int.castRingHom ℝ) (trialEnvironment t s P V p)

def parameterPolynomials (n r : ℕ) : Matrix (Fin r) (Fin r) (TrialPolynomial n r) :=
  fun i j => X (.parameter i j)

def rowPolynomials (n r : ℕ) : Matrix (Fin n) (Fin r) (TrialPolynomial n r) :=
  fun i j => X (.row i j)

/-- Numerator of t minus the inverse trace after clearing the positive determinant. -/
def scorePolynomial {n r m : ℕ} (Q : Matrix (Fin m) (Fin m) (TrialPolynomial n r)) :
    TrialPolynomial n r := X .threshold*Q.det-Q.adjugate.trace

def directScorePolynomial {n r k : ℕ} (f : Fin k → Fin n) : TrialPolynomial n r :=
  let V := (rowPolynomials n r).submatrix f id
  scorePolynomial (parameterPolynomials n r+Vᵀ*V)

def inverseScorePolynomial {n r k : ℕ} (f : Fin k → Fin n) : TrialPolynomial n r :=
  let V := (rowPolynomials n r).submatrix f id*parameterPolynomials n r
  scorePolynomial ((X (TrialVariable.ridge (n:=n) (r:=r)) : TrialPolynomial n r) • (1 : Matrix (Fin k) (Fin k) (TrialPolynomial n r))+V*Vᵀ)

private theorem eval_score {n r m : ℕ} (t s : ℝ) (P : Square r) (V : RMat n r) (p : Fin n → ℝ)
    (Q : Matrix (Fin m) (Fin m) (TrialPolynomial n r)) (M : Square m)
    (eq : Q.map (trialEvaluation t s P V p)=M) (pd : M.PosDef) :
    0<trialEvaluation t s P V p (scorePolynomial Q) ↔ M⁻¹.trace<t := by
  let e := trialEvaluation t s P V p
  have th : e (X .threshold)=t := by simp [e,trialEvaluation,trialEnvironment]
  have det : e Q.det=M.det := by
    exact (e.map_det Q).trans (congrArg Matrix.det eq)
  have adj : Q.adjugate.map e=M.adjugate := by
    exact (e.map_adjugate Q).trans (congrArg Matrix.adjugate eq)
  have tr : e Q.adjugate.trace=M.adjugate.trace := by
    rw [←adj]
    simp [Matrix.trace,Matrix.diag,Matrix.map_apply]
  unfold scorePolynomial
  change 0<e (X (TrialVariable.threshold (n:=n) (r:=r))*Q.det-Q.adjugate.trace) ↔ _
  rw [map_sub,map_mul,th,det,tr,sub_pos,Matrix.inv_def,Matrix.trace_smul,smul_eq_mul]
  simp only [Ring.inverse_eq_inv']
  rw [←div_eq_inv_mul,div_lt_iff₀ pd.det_pos]

theorem direct_score_polynomial_iff {n r k : ℕ} (t s : ℝ) (D : Square r) (pd : D.PosDef)
    (V : RMat n r) (p : Fin n → ℝ) (f : Fin k → Fin n) :
    0<trialEvaluation t s D V p (directScorePolynomial f) ↔ directRidge D (V.submatrix f id)<t := by
  let X := V.submatrix f id
  have pd' : (D+Xᵀ*X).PosDef := pd.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self X)
  apply eval_score _ _ _ _ _ _ _ _ pd'
  have row : (rowPolynomials n r).map (trialEvaluation t s D V p)=V := by
    ext i j; simp [rowPolynomials,Matrix.map_apply,trialEvaluation,trialEnvironment]
  have param : (parameterPolynomials n r).map (trialEvaluation t s D V p)=D := by
    ext i j; simp [parameterPolynomials,Matrix.map_apply,trialEvaluation,trialEnvironment]
  change (parameterPolynomials n r+_).map _=_
  rw [Matrix.map_add _ (map_add _),Matrix.map_mul]
  let e := trialEvaluation t s D V p
  change (parameterPolynomials n r).map e+(((rowPolynomials n r).map e).submatrix f id)ᵀ*
    (((rowPolynomials n r).map e).submatrix f id)=_
  rw [row,param]

theorem inverse_score_polynomial_iff {n r k : ℕ} (t s : ℝ) (hs : 0<s) (B : Square r)
    (V : RMat n r) (p : Fin n → ℝ) (f : Fin k → Fin n) :
    0<trialEvaluation t s B V p (inverseScorePolynomial f) ↔ inverseRidge s B (V.submatrix f id)<t := by
  let Y := V.submatrix f id*B
  have pd : (s • (1 : Square k)+Y*Yᵀ).PosDef := (Matrix.PosDef.one.smul hs).add_posSemidef
    (Matrix.posSemidef_self_mul_conjTranspose Y)
  apply eval_score _ _ _ _ _ _ _ _ pd
  let e := trialEvaluation t s B V p
  have row : (rowPolynomials n r).map e=V := by
    ext i j; simp [rowPolynomials,Matrix.map_apply,e,trialEvaluation,trialEnvironment]
  have param : (parameterPolynomials n r).map e=B := by
    ext i j; simp [parameterPolynomials,Matrix.map_apply,e,trialEvaluation,trialEnvironment]
  have ridge : ((X (TrialVariable.ridge (n:=n) (r:=r)) : TrialPolynomial n r) • (1:Matrix (Fin k) (Fin k) (TrialPolynomial n r))).map e=s • (1:Square k) := by
    ext i j; by_cases h : i=j <;> simp [e,trialEvaluation,trialEnvironment,Matrix.map_apply,h,Matrix.one_apply]
  rw [Matrix.map_add _ (map_add _),ridge,Matrix.map_mul]
  let W := (rowPolynomials n r).submatrix f id*parameterPolynomials n r
  have eqW : W.map e=Y := by
    rw [show W=(rowPolynomials n r).submatrix f id*parameterPolynomials n r from rfl,Matrix.map_mul]
    change ((rowPolynomials n r).map e).submatrix f id*(parameterPolynomials n r).map e=Y
    rw [row,param]
  change s • (1:Square k)+W.map e*(W.map e)ᵀ=_
  rw [eqW]

def isotropyPolynomial (n r : ℕ) (a b : Fin r) : TrialPolynomial n r :=
  (∑ i : Fin n, X (.probability i)*X (.row i a)*X (.row i b))-(if a=b then 1 else 0)

def framePolynomial (n r : ℕ) (a b : Fin r) : TrialPolynomial n r :=
  (∑ i : Fin n, X (.row i a)*X (.row i b))-(if a=b then (n:TrialPolynomial n r) else 0)

theorem isotropic_polynomial_iff {n r : ℕ} (t s : ℝ) (P : Square r) (V : RMat n r) (p : Fin n → ℝ) :
    let e := trialEvaluation t s P V p
    Isotropic p V ↔ (∀ i,0<e (X (.probability i))) ∧ e (∑ i : Fin n,X (.probability i))=1 ∧
      ∀ a b,e (isotropyPolynomial n r a b)=0 := by
  dsimp only
  simp only [isotropyPolynomial,trialEvaluation,map_sum,map_sub,map_mul,eval₂Hom_X',trialEnvironment,
    apply_ite,map_one,map_zero]
  constructor
  · intro h
    refine ⟨h.positive,h.mass,?_⟩
    intro a b
    have v := congrArg (fun C : Square r => C a b) h.moment
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Matrix.one_apply] at v
    by_cases h : a=b <;> simpa [h,mul_assoc,sub_eq_zero] using v
  · rintro ⟨pos,mass,mom⟩
    refine ⟨pos,mass,?_⟩
    ext a b
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Matrix.one_apply]
    by_cases h : a=b <;> simpa [h,mul_assoc,sub_eq_zero] using mom a b

theorem frame_polynomial_iff {n r : ℕ} (t s : ℝ) (P : Square r) (V : RMat n r) (p : Fin n → ℝ) :
    Vᵀ*V=(n:ℝ) • (1:Square r) ↔ ∀ a b,trialEvaluation t s P V p (framePolynomial n r a b)=0 := by
  constructor
  · intro h a b
    have v := congrArg (fun C : Square r => C a b) h
    by_cases e : a=b <;>
      simpa [framePolynomial,trialEvaluation,trialEnvironment,Matrix.mul_apply,Matrix.one_apply,e,sub_eq_zero] using v
  · intro h
    ext a b
    by_cases e : a=b <;>
      simpa [framePolynomial,trialEvaluation,trialEnvironment,Matrix.mul_apply,Matrix.one_apply,e,sub_eq_zero] using h a b

end
end VolumePaper.FixedEnd

