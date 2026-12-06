import VolumePaper.FixedEndIntegerNewton

namespace VolumePaper.FixedEnd
open Finset
open scoped BigOperators

/-- Executable polynomial syntax. The numerical interpreter can use any
computable ring represented by the input data. -/
inductive IntegerPolynomialExpr (n : ℕ)
  | constant : ℤ → IntegerPolynomialExpr n
  | variable : Fin n → IntegerPolynomialExpr n
  | add : IntegerPolynomialExpr n → IntegerPolynomialExpr n → IntegerPolynomialExpr n
  | neg : IntegerPolynomialExpr n → IntegerPolynomialExpr n
  | mul : IntegerPolynomialExpr n → IntegerPolynomialExpr n → IntegerPolynomialExpr n

namespace IntegerPolynomialExpr
variable {n : ℕ}

def eval {R : Type*} [CommRing R] (v : Fin n→R) : IntegerPolynomialExpr n → R
  | .constant z => z
  | .variable j => v j
  | .add s t => eval v s+eval v t
  | .neg s => -(eval v s)
  | .mul s t => eval v s*eval v t

theorem eval_hom {R T : Type*} [CommRing R] [CommRing T] (f : R→+*T)
    (v : Fin n→R) (a : IntegerPolynomialExpr n) :
    f (eval v a)=eval (fun i => f (v i)) a := by
  induction a <;> simp_all [eval]

def reindex {m : ℕ} (f : Fin n→Fin m) : IntegerPolynomialExpr n→IntegerPolynomialExpr m
  | .constant z => .constant z
  | .variable i => .variable (f i)
  | .add a b => .add (reindex f a) (reindex f b)
  | .neg a => .neg (reindex f a)
  | .mul a b => .mul (reindex f a) (reindex f b)

theorem eval_reindex {m : ℕ} {R : Type*} [CommRing R]
    (f : Fin n→Fin m) (v : Fin m→R) (a : IntegerPolynomialExpr n) :
    eval v (reindex f a)=eval (fun i => v (f i)) a := by
  induction a <;> simp_all [reindex,eval]

def addAll (L : List (IntegerPolynomialExpr n)) : IntegerPolynomialExpr n :=
  L.foldr .add (.constant 0)

theorem eval_addAll {R : Type*} [CommRing R] (v : Fin n→R) (L : List (IntegerPolynomialExpr n)) :
    eval v (addAll L)=(L.map (eval v)).sum := by
  induction L with
  | nil => simp [addAll,eval]
  | cons h t ih => simpa [addAll,eval] using congrArg (fun s => eval v h+s) ih

end IntegerPolynomialExpr

open IntegerPolynomialExpr

def integerElementaryExpr (n j : ℕ) : IntegerPolynomialExpr n :=
  if j=0 then .constant 1 else if h : j-1<n then .variable ⟨j-1,h⟩ else .constant 0

/-- Actual executable syntax for the Newton moment recursion. -/
def integerPowerSumExpr (n m : ℕ) : IntegerPolynomialExpr n :=
  if h : m=0 then .constant n else
    .add (.mul (.constant ((-1)^(m+1)*(m:ℤ))) (integerElementaryExpr n m))
      (.neg (addAll ((List.finRange m).map fun a =>
        if h' : 0<a.val then
          .mul (.mul (.constant ((-1)^a.val)) (integerElementaryExpr n a.val))
            (integerPowerSumExpr n (m-a.val))
        else .constant 0)))
termination_by m
decreasing_by omega

private theorem eval_integerElementaryExpr (n k : ℕ) :
    eval (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) (integerElementaryExpr n k)=
      integerElementaryVariable n k := by
  by_cases h : k=0
  · subst k; simp [integerElementaryExpr,integerElementaryVariable,eval]
  · by_cases hn : k-1<n <;> simp [integerElementaryExpr,integerElementaryVariable,eval,h,hn]

/-- The executable syntax denotes the same integer polynomial as
the formal Newton recurrence. -/
theorem integerPowerSumExpr_eval (n m : ℕ) :
    eval (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)) (integerPowerSumExpr n m)=
      integerPowerSum n m := by
  let v (i : Fin n) := (MvPolynomial.X i : MvPolynomial (Fin n) ℤ)
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases z : m=0
    · subst m
      simp [integerPowerSumExpr,integerPowerSum,eval]
    · rw [integerPowerSumExpr,integerPowerSum,dif_neg z,dif_neg z,eval,eval,eval,eval,eval_addAll]
      rw [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,eval_integerElementaryExpr,sub_eq_add_neg]
      congr 2
      rw [List.map_map]
      have each (i : Fin m) :
          eval v (if h' : 0<i.val then
            .mul (.mul (.constant ((-1)^i.val)) (integerElementaryExpr n i.val))
              (integerPowerSumExpr n (m-i.val))
            else .constant 0) =
          if 0<i.val then (-1)^i.val*integerElementaryVariable n i.val*integerPowerSum n (m-i.val) else 0 := by
        by_cases h : 0<i.val
        · rw [dif_pos h,if_pos h,eval,eval,eval,Int.cast_pow,Int.cast_neg,Int.cast_one,
            eval_integerElementaryExpr,ih _ (by omega)]
        · simp [h,eval]
      rw [show List.map (eval v ∘ (fun i : Fin m =>
            if h' : 0<i.val then
              .mul (.mul (.constant ((-1)^i.val)) (integerElementaryExpr n i.val))
                (integerPowerSumExpr n (m-i.val))
            else .constant 0)) (List.finRange m) =
          (List.finRange m).map (fun i => if 0<i.val then
             (-1)^i.val*integerElementaryVariable n i.val*integerPowerSum n (m-i.val) else 0) from
        congrArg (fun g : Fin m → MvPolynomial (Fin n) ℤ => (List.finRange m).map g)
          (funext each)]
      rw [show List.finRange m = List.ofFn (fun j : Fin m => j) by rfl,List.map_ofFn,List.sum_ofFn]
      simp only [Function.comp_apply]
      rw [Fin.sum_univ_eq_sum_range (fun i =>
        if 0<i then (-1)^i*integerElementaryVariable n i*integerPowerSum n (m-i) else 0),←sum_filter]
      let F := (antidiagonal m).filter (fun a => 0<a.1 ∧ a.1<m)
      have Fsum : (∑ a∈F.attach,(-1)^a.val.1*integerElementaryVariable n a.val.1*integerPowerSum n a.val.2)=
        ∑ a∈F,(-1)^a.1*integerElementaryVariable n a.1*integerPowerSum n a.2 :=
        sum_attach F (fun a => (-1)^a.1*integerElementaryVariable n a.1*integerPowerSum n a.2)
      rw [Fsum]
      apply sum_bij (fun i _ => (i,m-i))
      · intro i hi
        simp only [mem_filter,mem_range] at hi
        exact mem_filter.mpr ⟨mem_antidiagonal.mpr (by omega),hi.2,hi.1⟩
      · intro i _ j _ h
        exact congrArg Prod.fst h
      · intro j hj
        obtain ⟨h,h0,h1⟩ := mem_filter.mp hj
        have ee := mem_antidiagonal.mp h
        exact ⟨j.1,mem_filter.mpr ⟨mem_range.mpr h1,h0⟩,Prod.ext rfl (by omega)⟩
      · intros
        rfl

#print axioms integerPowerSumExpr_eval
end VolumePaper.FixedEnd
