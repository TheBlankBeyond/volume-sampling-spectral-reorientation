import VolumePaper.FixedEndSymbolicSampler
import VolumePaper.FixedEndElimQuery
import VolumePaper.FixedEndElimVariationCircuit
import VolumePaper.FixedEndIntegerHermiteExpr

namespace VolumePaper.FixedEnd
open Matrix Polynomial Finset Elimination
open scoped BigOperators

namespace IntegerRationalExpr

variable {m n : ℕ}

def rowDenProduct (M : Matrix (Fin n) (Fin n) (IntegerRationalExpr m)) (i : Fin n) :
    IntegerPolynomialExpr m :=
  (integerCircuit m).prod ((List.finRange n).map fun j => (M i j).denominator)

def rowDenExcept (M : Matrix (Fin n) (Fin n) (IntegerRationalExpr m)) (i j : Fin n) :
    IntegerPolynomialExpr m :=
  (integerCircuit m).prod ((List.finRange n).map fun t =>
    if t=j then .constant 1 else (M i t).denominator)

/-- Clear denominators by invertible diagonal congruence. There are no
divisions in the resulting integer polynomial matrix. -/
def congruenceNumerators (M : Matrix (Fin n) (Fin n) (IntegerRationalExpr m)) :
    Matrix (Fin n) (Fin n) (IntegerPolynomialExpr m) :=
  fun i j => .mul (.mul (M i j).numerator (rowDenExcept M i j)) (rowDenProduct M j)

theorem eval_rowDenProduct (M : Matrix (Fin n) (Fin n) (IntegerRationalExpr m))
    (v : Fin m→ℝ) (i : Fin n) :
    (rowDenProduct M i).eval v=∏ j,(M i j).denominator.eval v := by
  change (integerCircuitEvaluation v).value (rowDenProduct M i)=_
  rw [rowDenProduct,(integerCircuit m).value_prod (integerCircuitEvaluation v),List.map_map]
  rfl

theorem eval_rowDenExcept (M : Matrix (Fin n) (Fin n) (IntegerRationalExpr m))
    (v : Fin m→ℝ) (i j : Fin n) :
    (rowDenExcept M i j).eval v=∏ t∈univ.erase j,(M i t).denominator.eval v := by
  change (integerCircuitEvaluation v).value (rowDenExcept M i j)=_
  rw [rowDenExcept,(integerCircuit m).value_prod (integerCircuitEvaluation v),List.map_map]
  change (∏ t,((if t=j then .constant 1 else (M i t).denominator :
      IntegerPolynomialExpr m).eval v))=_
  rw [←prod_erase_mul _ _ (mem_univ j)]
  simp [IntegerPolynomialExpr.eval]
  apply prod_congr rfl
  intro x hx
  rw [if_neg (mem_erase.mp hx).1]

theorem eval_congruenceNumerators (M : Matrix (Fin n) (Fin n) (IntegerRationalExpr m))
    (v : Fin m→ℝ) (g : ∀ i j,(M i j).valid v) :
    (congruenceNumerators M).map (IntegerPolynomialExpr.eval v)=
      diagonal (fun i => (rowDenProduct M i).eval v) *
        (M.map (IntegerRationalExpr.eval v)) * diagonal (fun i => (rowDenProduct M i).eval v) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply,congruenceNumerators,IntegerPolynomialExpr.eval,mul_diagonal,
    diagonal_mul,eval_rowDenExcept]
  rw [eval_rowDenProduct M v i,←prod_erase_mul _ _ (mem_univ j),IntegerRationalExpr.eval]
  field_simp [(g i j).1]

theorem rowDenProduct_nonzero (M : Matrix (Fin n) (Fin n) (IntegerRationalExpr m))
    (v : Fin m→ℝ) (g : ∀ i j,(M i j).valid v) (i : Fin n) :
    (rowDenProduct M i).eval v≠0 := by
  rw [eval_rowDenProduct]
  exact prod_ne_zero_iff.mpr (fun j _ => (g i j).1)

end IntegerRationalExpr

namespace Elimination
open IntegerRationalExpr

theorem signature_diagonal_congruence {n : ℕ} (D : Fin n→ℝ) (d : ∀ i,D i≠0)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    signedSignature (diagonal D*M*diagonal D).toQuadraticForm'=
      signedSignature M.toQuadraticForm' := by
  have h := quadratic_matrix_comp M (diagonal D)
  rw [diagonal_transpose] at h
  rw [←h,signedSignature,signedSignature]
  have sur : Function.Surjective (diagonal D).mulVecLin := by
    intro b
    refine ⟨fun i => b i/D i,?_⟩
    funext i
    simp only [mulVecLin_apply,Matrix.mulVec_diagonal]
    field_simp [d i]
  rw [sigPos_comp_surjective _ _ sur,sigNeg_comp_surjective _ _ sur]

def hermiteCharacteristic {m : ℕ} (r d : ℕ) (P Q : ℕ→IntegerRationalExpr m) :
    List (IntegerPolynomialExpr m) :=
  let M : Matrix (Fin r) (Fin r) (IntegerRationalExpr m) :=
    fun i j => hermiteEntryExpr r d P Q i j
  (integerCircuit m).charpoly (congruenceNumerators M)

theorem eval_integerNewton_powerSum (n k : ℕ) (v : Fin n→ℝ) :
    (integerPowerSumExpr n k).eval v=MvPolynomial.eval v (powerSumPolynomial n k) := by
  let f := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) v
  have hf : (MvPolynomial.eval v).comp (MvPolynomial.map (Int.castRingHom ℝ))=f := by
    apply MvPolynomial.ringHom_ext <;> intro i <;> simp [f]
  rw [powerSumPolynomial,←RingHom.comp_apply,hf,←integerPowerSumExpr_eval]
  simpa only [f,MvPolynomial.eval₂Hom_X'] using
    (IntegerPolynomialExpr.eval_hom f (fun i => MvPolynomial.X i) (integerPowerSumExpr n k)).symm

/-- The symbolic matrix query agrees with the actual root-counting
functional. The input coefficient lists are evaluated at one point of a
degree stratum, where the leading coefficient is nonzero. -/
theorem hermite_characteristic_query {m r d : ℕ} (v : Fin m→ℝ)
    (P Q : ℕ→IntegerRationalExpr m) (p q : ℝ[X])
    (hp : p≠0) (hr : p.natDegree=r) (hd : q.degree<d)
    (Pvalid : ∀ j≤r,(P j).valid v) (Qvalid : ∀ j<d,(Q j).valid v)
    (Peq : ∀ j≤r,(P j).eval v=p.coeff j) (Qeq : ∀ j<d,(Q j).eval v=q.coeff j) :
    (signedVariationCount r (fun i => SignType.sign
      ((SymbolicPolynomial.coeff (hermiteCharacteristic r d P Q) i).eval v)) : ℝ)=tarskiQuery p q := by
  subst r
  let r := p.natDegree
  let M : Matrix (Fin r) (Fin r) (IntegerRationalExpr m) := fun i j => hermiteEntryExpr r d P Q i j
  let Z := congruenceNumerators M
  let D (i : Fin r) := (rowDenProduct M i).eval v
  have nz : (P r).eval v≠0 := by
    rw [Peq _ le_rfl,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hp
  have valid (i j : Fin r) : (M i j).valid v :=
    (hermite_entry_expr_valid_eval v r d P Q Pvalid nz Qvalid i j).1
  have Mphys : M.map (IntegerRationalExpr.eval v)=hermiteMatrix p q := by
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply,show M i j=hermiteEntryExpr r d P Q i j from rfl,
      (hermite_entry_expr_valid_eval v r d P Q Pvalid nz Qvalid i j).2,
      hermiteMatrix_coefficients hp q hd]
    apply sum_congr rfl
    intro k _
    rw [Qeq k k.isLt,eval_integerNewton_powerSum]
    have ff : (fun l : Fin r => (-1:ℝ)^(l.val+1)*(P (r-(l.val+1))).eval v/(P r).eval v)=
        rootCoefficient p := by
      funext l
      rw [Peq _ (Nat.sub_le _ _),Peq r le_rfl]
      unfold rootCoefficient
      rw [coeff_natDegree]
    rw [ff]
  have cong : Z.map (IntegerPolynomialExpr.eval v)=diagonal D * hermiteMatrix p q * diagonal D := by
    rw [show Z=congruenceNumerators M from rfl,eval_congruenceNumerators M v valid,Mphys]
  have symm : (Z.map (IntegerPolynomialExpr.eval v)).IsHermitian := by
    rw [cong]
    have h := hermiteMatrix_isHermitian p q
    change (hermiteMatrix p q)ᴴ=hermiteMatrix p q at h
    change (diagonal D * hermiteMatrix p q * diagonal D)ᴴ=_
    have dd : (diagonal D)ᴴ=diagonal D := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial,diagonal_transpose]
    simp only [conjTranspose_mul,dd,h,Matrix.mul_assoc]
  have char : SymbolicPolynomial.value v (hermiteCharacteristic r d P Q) =
      (Z.map (IntegerPolynomialExpr.eval v)).charpoly :=
    (integerCircuit m).value_charpoly (integerCircuitEvaluation v) Z
  have scope : (Z.map (IntegerPolynomialExpr.eval v)).charpoly.natDegree=r := by simp
  have cz : (Z.map (IntegerPolynomialExpr.eval v)).charpoly≠0 :=
    (Matrix.charpoly_monic _).ne_zero
  have es (i : ℕ) : (SymbolicPolynomial.coeff (hermiteCharacteristic r d P Q) i).eval v =
      ((Z.map (IntegerPolynomialExpr.eval v)).charpoly).coeff i := by
    rw [SymbolicPolynomial.coeff_value,char]
  let F := (Z.map (IntegerPolynomialExpr.eval v)).charpoly
  have eq : (fun i : ℕ => SignType.sign ((SymbolicPolynomial.coeff (hermiteCharacteristic r d P Q) i).eval v))=
      (fun i => SignType.sign (F.coeff i)) := funext fun i => congrArg SignType.sign (es i)
  change (signedVariationCount r (fun i : ℕ => SignType.sign
    ((SymbolicPolynomial.coeff (hermiteCharacteristic r d P Q) i).eval v)) : ℝ)=_
  rw [eq]
  have variation := signedVariationCount_polynomial F cz
  change F.natDegree=r at scope
  rw [scope] at variation
  rw [variation]
  push_cast
  rw [←signature_matrix_charpoly _ symm,cong,
    signature_diagonal_congruence D (rowDenProduct_nonzero M v valid),
    hermiteMatrix_signature hp q]

#print axioms hermite_characteristic_query

end Elimination
end VolumePaper.FixedEnd
