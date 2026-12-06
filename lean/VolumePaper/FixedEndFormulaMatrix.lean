import VolumePaper.FixedEndFormulaEncoding
import VolumePaper.FixedEndEffectivePolynomials
import Mathlib.LinearAlgebra.Matrix.Adjugate

namespace VolumePaper.FixedEnd
open Matrix Finset MvPolynomial VolumePaper.Model
open scoped BigOperators

namespace NamedIntegerTerm
variable {V W : Type}

/-- Executable finite determinant and diagonal cofactor sum. -/
def determinant : (d : ℕ)→Matrix (Fin d) (Fin d) (NamedIntegerTerm V)→NamedIntegerTerm V
  | 0,_ => .c 1
  | d+1,A => sum (d+1) (fun j => .mul (.mul (.c ((-1) ^ j.val)) (A 0 j))
      (determinant d (A.submatrix Fin.succ j.succAbove)))

theorem value_determinant {K : Type*} [CommRing K] (v : V→K) (d : ℕ)
    (A : Matrix (Fin d) (Fin d) (NamedIntegerTerm V)) :
    (determinant d A).value v=(A.map (value v)).det := by
  induction d with
  | zero => simp [determinant,value]
  | succ d ih =>
    rw [determinant,value_sum,Matrix.det_succ_row_zero]
    apply sum_congr rfl
    intro i _
    simp only [value,Int.cast_pow,Int.cast_neg,Int.cast_one,ih]
    rfl

def cofactorTrace : (d : ℕ)→Matrix (Fin d) (Fin d) (NamedIntegerTerm V)→NamedIntegerTerm V
  | 0,_ => .c 0
  | d+1,A => sum (d+1) (fun j => determinant d (A.submatrix j.succAbove j.succAbove))

theorem value_cofactorTrace {K : Type*} [CommRing K] (v : V→K) (d : ℕ)
    (A : Matrix (Fin d) (Fin d) (NamedIntegerTerm V)) :
    (cofactorTrace d A).value v=(A.map (value v)).adjugate.trace := by
  cases d with
  | zero => simp [cofactorTrace,value,Matrix.trace]
  | succ d =>
    rw [cofactorTrace,value_sum,Matrix.trace]
    apply sum_congr rfl
    intro i _
    rw [Matrix.diag_apply,Matrix.adjugate_fin_succ_eq_det_submatrix,value_determinant]
    rw [←two_mul,Even.neg_one_pow (even_two_mul _),one_mul]
    rfl

def subst (f : V→NamedIntegerTerm W) : NamedIntegerTerm V→NamedIntegerTerm W
  | .c z => .c z
  | .var i => f i
  | .add a b => .add (subst f a) (subst f b)
  | .neg a => .neg (subst f a)
  | .mul a b => .mul (subst f a) (subst f b)

theorem value_subst {K : Type*} [CommRing K] (v : W→K) (f : V→NamedIntegerTerm W) (p : NamedIntegerTerm V) :
    (p.subst f).value v=p.value (fun i => (f i).value v) := by induction p <;> simp_all [value,subst]

def productMatrix {r s t : ℕ} (A : Matrix (Fin r) (Fin s) (NamedIntegerTerm V))
    (B : Matrix (Fin s) (Fin t) (NamedIntegerTerm V)) : Matrix (Fin r) (Fin t) (NamedIntegerTerm V) :=
  fun i j => sum s (fun l => .mul (A i l) (B l j))

def plusMatrix {r s : ℕ} (A B : Matrix (Fin r) (Fin s) (NamedIntegerTerm V)) :
    Matrix (Fin r) (Fin s) (NamedIntegerTerm V) := fun i j => .add (A i j) (B i j)

theorem value_productMatrix {K : Type*} [CommRing K] (v : V→K) {r s t : ℕ}
    (A : Matrix (Fin r) (Fin s) (NamedIntegerTerm V)) (B : Matrix (Fin s) (Fin t) (NamedIntegerTerm V)) :
    (productMatrix A B).map (value v)=A.map (value v)*B.map (value v) := by
  ext i j
  simp [productMatrix,Matrix.map_apply,value_sum,value,Matrix.mul_apply]
theorem value_plusMatrix {K : Type*} [CommRing K] (v : V→K) {r s : ℕ}
    (A B : Matrix (Fin r) (Fin s) (NamedIntegerTerm V)) :
    (plusMatrix A B).map (value v)=A.map (value v)+B.map (value v) := by rfl

def inverseNumerator {d : ℕ} (t : NamedIntegerTerm V) (A : Matrix (Fin d) (Fin d) (NamedIntegerTerm V)) :
    NamedIntegerTerm V := .add (.mul t (determinant d A)) (.neg (cofactorTrace d A))

theorem value_inverseNumerator {K : Type*} [CommRing K] (v : V→K) {d : ℕ} (t : NamedIntegerTerm V)
    (A : Matrix (Fin d) (Fin d) (NamedIntegerTerm V)) :
    (inverseNumerator t A).value v=t.value v*(A.map (value v)).det-(A.map (value v)).adjugate.trace := by
  simp [inverseNumerator,value,value_determinant,value_cofactorTrace,sub_eq_add_neg]

end NamedIntegerTerm
open NamedIntegerTerm

abbrev TrialTerm (n r : ℕ) := NamedIntegerTerm (TrialVariable n r)
def trialParameterTerms (n r : ℕ) : Matrix (Fin r) (Fin r) (TrialTerm n r) := fun i j => .var (.parameter i j)
def trialRowTerms (n r : ℕ) : Matrix (Fin n) (Fin r) (TrialTerm n r) := fun i j => .var (.row i j)

def directScoreTerm {n r k : ℕ} (f : Fin k→Fin n) : TrialTerm n r :=
  let X := (trialRowTerms n r).submatrix f id
  inverseNumerator (.var .threshold) (plusMatrix (trialParameterTerms n r) (productMatrix Xᵀ X))

def inverseScoreTerm {n r k : ℕ} (f : Fin k→Fin n) : TrialTerm n r :=
  let X := (trialRowTerms n r).submatrix f id
  let Y := productMatrix X (trialParameterTerms n r)
  let S : Matrix (Fin k) (Fin k) (TrialTerm n r) := fun i j => if i=j then .var .ridge else .c 0
  inverseNumerator (.var .threshold) (plusMatrix S (productMatrix Y Yᵀ))

theorem direct_score_term_denotes {n r k : ℕ} (f : Fin k→Fin n) :
    (directScoreTerm (r:=r) f).value (fun t => (MvPolynomial.X t : TrialPolynomial n r))=directScorePolynomial f := by
  simp only [directScoreTerm,value_inverseNumerator,value,value_plusMatrix,value_productMatrix]
  rfl

theorem inverse_score_term_denotes {n r k : ℕ} (f : Fin k→Fin n) :
    (inverseScoreTerm (r:=r) f).value (fun t => (MvPolynomial.X t : TrialPolynomial n r))=inverseScorePolynomial f := by
  let v := fun t : TrialVariable n r => (MvPolynomial.X t : TrialPolynomial n r)
  let T := (trialRowTerms n r).submatrix f id
  let Y := productMatrix T (trialParameterTerms n r)
  let S : Matrix (Fin k) (Fin k) (TrialTerm n r) := fun i j => if i=j then .var .ridge else .c 0
  have s : S.map (value v)=(MvPolynomial.X (TrialVariable.ridge (n:=n) (r:=r)):TrialPolynomial n r) • (1 : Matrix (Fin k) (Fin k) (TrialPolynomial n r)) := by
    ext i j
    by_cases h : i=j <;> simp [S,v,Matrix.map_apply,Matrix.one_apply,Matrix.smul_apply,h,value]
  change (inverseNumerator (.var .threshold) (plusMatrix S (productMatrix Y Yᵀ))).value v=_
  rw [value_inverseNumerator,value_plusMatrix,value_productMatrix,s,show Yᵀ.map (value v)=(Y.map (value v))ᵀ from rfl,
    show Y.map (value v)=T.map (value v)*(trialParameterTerms n r).map (value v) from value_productMatrix _ _ _]
  rfl

theorem NamedIntegerTerm.value_hom {V : Type} {K L : Type*} [CommRing K] [CommRing L] (g : K→+*L)
    (v : V→K) (t : NamedIntegerTerm V) : g (t.value v)=t.value (fun i => g (v i)) := by
  induction t <;> simp_all [value]

theorem trial_term_eval {n r : ℕ} (t : TrialTerm n r) (w : TrialVariable n r→ℝ) :
    (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) w) (t.value (fun i => (MvPolynomial.X i: TrialPolynomial n r)))=t.value w := by
  rw [value_hom]; simp only [MvPolynomial.eval₂Hom_X']

end VolumePaper.FixedEnd

