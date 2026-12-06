import VolumePaper.FixedEndIntegerUnivariate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Data.Fintype.Perm

namespace VolumePaper.FixedEnd
open Matrix Finset Polynomial
open scoped BigOperators

/-- Operations on expressions and their evaluation into a commutative ring.
The source syntax does not need to satisfy ring identities. -/
structure CoefficientCircuit (A : Type*) where
  integer : ℤ→A
  add : A→A→A
  mul : A→A→A
  neg : A→A

namespace CoefficientCircuit
variable {A R : Type*}

structure Evaluation (S : CoefficientCircuit A) (R : Type*) [CommRing R] where
  value : A→R
  integer : ∀ z,value (S.integer z)=z
  add : ∀ a b,value (S.add a b)=value a+value b
  mul : ∀ a b,value (S.mul a b)=value a*value b
  neg : ∀ a,value (S.neg a)=-value a

def sum (S : CoefficientCircuit A) (as : List A) : A :=
  as.foldr S.add (S.integer 0)

def prod (S : CoefficientCircuit A) (as : List A) : A :=
  as.foldr S.mul (S.integer 1)

theorem value_sum [CommRing R] (S : CoefficientCircuit A) (e : Evaluation S R) (as : List A) :
    e.value (S.sum as)=(as.map e.value).sum := by
  induction as with
  | nil => simp [sum,e.integer]
  | cons a as ih =>
    change e.value (S.add a (S.sum as))=_
    simp [e.add,ih]

theorem value_prod [CommRing R] (S : CoefficientCircuit A) (e : Evaluation S R) (as : List A) :
    e.value (S.prod as)=(as.map e.value).prod := by
  induction as with
  | nil => simp [prod,e.integer]
  | cons a as ih =>
    change e.value (S.mul a (S.prod as))=_
    simp [e.mul,ih]

def perms (n : ℕ) : List (Equiv.Perm (Fin n)) :=
  permsOfList (List.finRange n)

theorem perms_nodup (n : ℕ) : (perms n).Nodup :=
  nodup_permsOfList (List.nodup_finRange _)

theorem mem_perms {n : ℕ} (σ : Equiv.Perm (Fin n)) : σ∈perms n := by
  apply mem_permsOfList_of_mem
  simp

/-- A completely finite Leibniz circuit with explicit permutation
enumeration. It can be interpreted as a symbolic determinant. -/
def det (S : CoefficientCircuit A) {n : ℕ} (M : Matrix (Fin n) (Fin n) A) : A :=
  S.sum ((perms n).map fun σ =>
    S.mul (S.integer (Equiv.Perm.sign σ : ℤ))
      (S.prod ((List.finRange n).map fun i => M (σ i) i)))

theorem value_det [CommRing R] (S : CoefficientCircuit A) (e : Evaluation S R) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) :
    e.value (S.det M)=(M.map e.value).det := by
  classical
  rw [det,S.value_sum e,List.map_map,Matrix.det_apply']
  simp only [Function.comp_def,e.mul,e.integer,S.value_prod e,List.map_map,Matrix.map_apply]
  rw [←List.sum_toFinset _ (l:=perms n) (perms_nodup n)]
  have pn : (perms n).toFinset=univ := by
    ext σ
    simp [mem_perms]
  rw [pn]
  apply sum_congr rfl
  intro σ _
  congr 1

def polynomial (S : CoefficientCircuit A) : CoefficientCircuit (List A) where
  integer z := [S.integer z]
  add := CoefficientList.add S.add
  mul := CoefficientList.mul (S.integer 0) S.add S.mul
  neg as := as.map S.neg

noncomputable def polynomialEvaluation [CommRing R] (S : CoefficientCircuit A)
    (e : Evaluation S R) : Evaluation S.polynomial R[X] where
  value := CoefficientList.interpret e.value
  integer z := by simp [polynomial,CoefficientList.interpret,e.integer]
  add := CoefficientList.interpret_add _ _ e.add
  mul := CoefficientList.interpret_mul _ _ _ _ (by simp [e.integer]) e.add e.mul
  neg := CoefficientList.interpret_map_neg _ _ e.neg

/-- The executable characteristic circuit for an interpreted matrix. -/
def charpoly (S : CoefficientCircuit A) {n : ℕ} (M : Matrix (Fin n) (Fin n) A) : List A :=
  S.polynomial.det (fun i j => [S.neg (M i j), S.integer (if i=j then 1 else 0)])

theorem value_charpoly [CommRing R] (S : CoefficientCircuit A) (e : Evaluation S R) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) :
    CoefficientList.interpret e.value (S.charpoly M)=(M.map e.value).charpoly := by
  change (S.polynomialEvaluation e).value (S.charpoly M)=_
  rw [charpoly,value_det,Matrix.charpoly]
  congr 1
  apply Matrix.ext
  intro i j
  change CoefficientList.interpret e.value [S.neg (M i j),S.integer (if i=j then 1 else 0)] = _
  by_cases h : i=j <;> simp [CoefficientList.interpret,e.neg,e.integer,Matrix.charmatrix,Matrix.scalar,h]
  <;> ring

end CoefficientCircuit

#print axioms CoefficientCircuit.value_det
#print axioms CoefficientCircuit.value_charpoly
end VolumePaper.FixedEnd
