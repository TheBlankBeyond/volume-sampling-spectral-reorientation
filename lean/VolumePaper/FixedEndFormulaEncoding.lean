import VolumePaper.FixedEndFirstOrderSyntax
import Mathlib.Tactic.Tauto

namespace VolumePaper.FixedEnd
open scoped BigOperators

/-- Integer syntax with typed names. Names are resolved to de Bruijn slots
at compilation, so vector quantifiers can be written without index shifts. -/
inductive NamedIntegerTerm (V : Type)
  | c : ℤ→NamedIntegerTerm V
  | var : V→NamedIntegerTerm V
  | add : NamedIntegerTerm V→NamedIntegerTerm V→NamedIntegerTerm V
  | neg : NamedIntegerTerm V→NamedIntegerTerm V
  | mul : NamedIntegerTerm V→NamedIntegerTerm V→NamedIntegerTerm V

namespace NamedIntegerTerm
variable {V W : Type}

def value {K : Type*} [CommRing K] (v : V→K) : NamedIntegerTerm V→K
  | .c z => z
  | .var j => v j
  | .add x y => value v x+value v y
  | .neg x => -value v x
  | .mul x y => value v x*value v y

def rename (f : V→W) : NamedIntegerTerm V→NamedIntegerTerm W
  | .c z => .c z
  | .var j => .var (f j)
  | .add x y => .add (rename f x) (rename f y)
  | .neg x => .neg (rename f x)
  | .mul x y => .mul (rename f x) (rename f y)

theorem value_rename {K : Type*} [CommRing K] (v : W→K) (f : V→W) (p : NamedIntegerTerm V) :
    (p.rename f).value v=p.value (fun j => v (f j)) := by induction p <;> simp_all [value,rename]

def compile {n : ℕ} (loc : V→Fin n) : NamedIntegerTerm V→IntegerPolynomialExpr n
  | .c z => .constant z
  | .var j => .variable (loc j)
  | .add x y => .add (compile loc x) (compile loc y)
  | .neg x => .neg (compile loc x)
  | .mul x y => .mul (compile loc x) (compile loc y)

theorem eval_compile {K : Type*} [CommRing K] {n : ℕ} (loc : V→Fin n) (v : Fin n→K) (p : NamedIntegerTerm V) :
    (p.compile loc).eval v=p.value (fun j => v (loc j)) := by induction p <;> simp_all [IntegerPolynomialExpr.eval,compile,value]

def lift {d : ℕ} (p : NamedIntegerTerm V) : NamedIntegerTerm (Fin d ⊕ V) := p.rename Sum.inr

def bound {d : ℕ} (j : Fin d) : NamedIntegerTerm (Fin d ⊕ V) := .var (.inl j)

def sum (d : ℕ) (f : Fin d→NamedIntegerTerm V) : NamedIntegerTerm V :=
  (List.ofFn f).foldr .add (.c 0)

theorem value_sum {K : Type*} [CommRing K] (v : V→K) (d : ℕ) (f : Fin d→NamedIntegerTerm V) :
    (sum d f).value v=∑ j,(f j).value v := by
  have h (l : List (NamedIntegerTerm V)) : (l.foldr NamedIntegerTerm.add (NamedIntegerTerm.c 0)).value v=(l.map (value v)).sum := by
    induction l with
    | nil => simp [value]
    | cons x t ih => simp [value,ih]
  rw [sum,h,List.map_ofFn,List.sum_ofFn]
  rfl

end NamedIntegerTerm

/-- Block quantification over d real coordinates with a typed outer scope. -/
inductive NamedRealFormula : Type→Type 1
  | truth {V} : Bool→NamedRealFormula V
  | sign {V} : NamedIntegerTerm V→SignType→NamedRealFormula V
  | both {V} : NamedRealFormula V→NamedRealFormula V→NamedRealFormula V
  | neg {V} : NamedRealFormula V→NamedRealFormula V
  | vecEx {V} (d : ℕ) : NamedRealFormula (Fin d ⊕ V)→NamedRealFormula V

namespace NamedRealFormula
variable {V : Type}

noncomputable def holds : {V : Type}→(V→ℝ)→NamedRealFormula V→Prop
  | _,_,.truth b => b=true
  | _,v,.sign a s => SignType.sign (a.value v)=s
  | _,v,.both p q => holds v p ∧ holds v q
  | _,v,.neg p => ¬holds v p
  | _,v,.vecEx d p => ∃ w : Fin d→ℝ,holds (Sum.elim w v) p

def vecAll (d : ℕ) (p : NamedRealFormula (Fin d ⊕ V)) : NamedRealFormula V := .neg (.vecEx d (.neg p))
def impl (p q : NamedRealFormula V) : NamedRealFormula V := .neg (.both p (.neg q))
def either (p q : NamedRealFormula V) : NamedRealFormula V := .neg (.both (.neg p) (.neg q))
def equiv (p q : NamedRealFormula V) : NamedRealFormula V := .both (impl p q) (impl q p)

@[simp] theorem holds_vecAll (v : V→ℝ) (d : ℕ) (p : NamedRealFormula (Fin d ⊕ V)) :
    holds v (vecAll d p) ↔ ∀ w : Fin d→ℝ,holds (Sum.elim w v) p := by simp [vecAll,holds]
@[simp] theorem holds_impl (v : V→ℝ) (p q : NamedRealFormula V) : holds v (impl p q) ↔ (holds v p → holds v q) := by
  simp [impl,holds]
@[simp] theorem holds_either (v : V→ℝ) (p q : NamedRealFormula V) : holds v (either p q) ↔ holds v p ∨ holds v q := by
  simp only [either,holds]; tauto
@[simp] theorem holds_equiv (v : V→ℝ) (p q : NamedRealFormula V) : holds v (equiv p q) ↔ (holds v p ↔ holds v q) := by
  simp only [equiv,holds,holds_impl,iff_iff_implies_and_implies]

def allList {A : Type} (l : List A) (f : A→NamedRealFormula V) : NamedRealFormula V :=
  (l.map f).foldr .both (.truth true)
def anyList {A : Type} (l : List A) (f : A→NamedRealFormula V) : NamedRealFormula V :=
  .neg (allList l (fun j => .neg (f j)))
def allFin (n : ℕ) (f : Fin n→NamedRealFormula V) := allList (List.finRange n) f
def anyFin (n : ℕ) (f : Fin n→NamedRealFormula V) := anyList (List.finRange n) f

@[simp] theorem holds_allList {A : Type} (v : V→ℝ) (l : List A) (f : A→NamedRealFormula V) :
    holds v (allList l f) ↔ ∀ a∈l,holds v (f a) := by
  induction l with
  | nil => simp [allList,holds]
  | cons a l h =>
    change (holds v (f a) ∧ holds v (allList l f)) ↔ _
    rw [h,List.forall_mem_cons]

@[simp] theorem holds_anyList {A : Type} (v : V→ℝ) (l : List A) (f : A→NamedRealFormula V) :
    holds v (anyList l f) ↔ ∃ a∈l,holds v (f a) := by simp [anyList,holds]

@[simp] theorem holds_allFin (v : V→ℝ) (n : ℕ) (f : Fin n→NamedRealFormula V) :
    holds v (allFin n f) ↔ ∀ a,holds v (f a) := by simp [allFin]
@[simp] theorem holds_anyFin (v : V→ℝ) (n : ℕ) (f : Fin n→NamedRealFormula V) :
    holds v (anyFin n f) ↔ ∃ a,holds v (f a) := by simp [anyFin]

def less (p q : NamedIntegerTerm V) : NamedRealFormula V := .sign (.add q (.neg p)) 1
def equal (p q : NamedIntegerTerm V) : NamedRealFormula V := .sign (.add q (.neg p)) 0
def le (p q : NamedIntegerTerm V) : NamedRealFormula V := .neg (less q p)
@[simp] theorem holds_less (v : V→ℝ) (p q : NamedIntegerTerm V) :
    holds v (less p q) ↔ p.value v<q.value v := by simp [less,holds,NamedIntegerTerm.value,←sub_eq_add_neg,sign_eq_one_iff]
@[simp] theorem holds_equal (v : V→ℝ) (p q : NamedIntegerTerm V) :
    holds v (equal p q) ↔ p.value v=q.value v := by rw [equal,holds,sign_eq_zero_iff]; change q.value v+ -p.value v=0 ↔ _; rw [←sub_eq_add_neg,sub_eq_zero,eq_comm]
@[simp] theorem holds_le (v : V→ℝ) (p q : NamedIntegerTerm V) :
    holds v (le p q) ↔ p.value v≤q.value v := by simp [le,holds]

private def blockSlot (n : ℕ) : (d : ℕ)→Fin d→Fin (n+d)
  | 0,i => i.elim0
  | d+1,i => Fin.cases 0 (fun j => (blockSlot n d j).succ) i
private def outerSlot (n : ℕ) : (d : ℕ)→Fin n→Fin (n+d)
  | 0,i => i
  | d+1,i => (outerSlot n d i).succ
private def joinEnv {K : Type*} {n : ℕ} (v : Fin n→K) : (d : ℕ)→(Fin d→K)→Fin (n+d)→K
  | 0,_ => v
  | d+1,w => Fin.cases (w 0) (joinEnv v d (fun j => w j.succ))

private theorem block_lookup {n : ℕ} (v : Fin n→ℝ) (d : ℕ) (w : Fin d→ℝ) (i : Fin d) :
    joinEnv v d w (blockSlot n d i)=w i := by
  induction d with
  | zero => exact i.elim0
  | succ d h =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact h _ j
private theorem outer_lookup {n : ℕ} (v : Fin n→ℝ) (d : ℕ) (w : Fin d→ℝ) (i : Fin n) :
    joinEnv v d w (outerSlot n d i)=v i := by
  induction d with
  | zero => rfl
  | succ d h => exact h _

private def close (n : ℕ) : (d : ℕ)→IntegerRealFormula (n+d)→IntegerRealFormula n
  | 0,p => p
  | d+1,p => close n d (.ex p)

private theorem holds_close {n : ℕ} (v : Fin n→ℝ) (d : ℕ) (p : IntegerRealFormula (n+d)) :
    IntegerRealFormula.holds v (close n d p) ↔ ∃ w : Fin d→ℝ,IntegerRealFormula.holds (joinEnv v d w) p := by
  induction d with
  | zero => exact ⟨fun h => ⟨Fin.elim0,h⟩,fun ⟨_,h⟩ => h⟩
  | succ d ih =>
    rw [close,ih]
    constructor
    · rintro ⟨w,x,h⟩
      refine ⟨Fin.cases x w,?_⟩
      simpa only [joinEnv,Fin.cases_zero,Fin.cases_succ] using h
    · rintro ⟨w,h⟩
      exact ⟨fun j => w j.succ,w 0,h⟩

def compile : {V : Type}→{n : ℕ}→(V→Fin n)→NamedRealFormula V→IntegerRealFormula n
  | _,_,_,.truth b => .qfree (.truth b)
  | _,_,f,.sign t s => .qfree (.atom (t.compile f) s)
  | _,_,f,.both p q => .both (compile f p) (compile f q)
  | _,_,f,.neg p => .neg (compile f p)
  | _,n,f,.vecEx d p => close n d (compile (Sum.elim (blockSlot n d) (fun j => outerSlot n d (f j))) p)

theorem compile_correct {V : Type} (p : NamedRealFormula V) {n : ℕ} (f : V→Fin n) (v : Fin n→ℝ) :
    IntegerRealFormula.holds v (compile f p) ↔ holds (fun j => v (f j)) p := by
  induction p generalizing n with
  | truth b => rfl
  | sign t s => simp [compile,IntegerRealFormula.holds,SignTestFormula.interpret,holds,NamedIntegerTerm.eval_compile]
  | both p q hp hq => exact and_congr (hp f v) (hq f v)
  | neg p hp => exact not_congr (hp f v)
  | vecEx d p hp =>
    simp only [compile,holds_close,holds]
    apply exists_congr
    intro w
    rw [hp]
    have e : (fun j => joinEnv v d w (Sum.elim (blockSlot n d) (fun j => outerSlot n d (f j)) j))=
        Sum.elim w (fun j => v (f j)) := by
      funext j
      cases j with
      | inl i => exact block_lookup v d w i
      | inr i => exact outer_lookup v d w (f i)
    rw [e]

end NamedRealFormula
end VolumePaper.FixedEnd

