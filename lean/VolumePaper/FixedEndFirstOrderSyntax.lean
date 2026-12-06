import VolumePaper.FixedEndIntegerNewtonExpr
import Mathlib.Data.Sign.Basic
import Mathlib.Data.Real.Basic

namespace VolumePaper.FixedEnd

/-- Quantifier-free Boolean syntax with explicit finite atomic observations.
The same syntax can be evaluated over the reals for semantics or over
integer signs for a verified closed-form decision. -/
inductive SignTestFormula (A : Type*)
  | truth : Bool → SignTestFormula A
  | atom : A → SignType → SignTestFormula A
  | both : SignTestFormula A → SignTestFormula A → SignTestFormula A
  | either : SignTestFormula A → SignTestFormula A → SignTestFormula A
  | neg : SignTestFormula A → SignTestFormula A

namespace SignTestFormula
variable {A B : Type*}

def interpret (read : A→SignType) : SignTestFormula A→Bool
  | .truth b => b
  | .atom a s => decide (read a=s)
  | .both p q => interpret read p && interpret read q
  | .either p q => interpret read p || interpret read q
  | .neg p => !(interpret read p)

def map (f : A→B) : SignTestFormula A→SignTestFormula B
  | .truth b => .truth b
  | .atom a s => .atom (f a) s
  | .both p q => .both (map f p) (map f q)
  | .either p q => .either (map f p) (map f q)
  | .neg p => .neg (map f p)

theorem interpret_map (f : A→B) (read : B→SignType) (P : SignTestFormula A) :
    interpret read (map f P)=interpret (fun i => read (f i)) P := by
  induction P <;> simp_all [interpret,map]

def compileOr (ps : List (SignTestFormula A)) : SignTestFormula A :=
  ps.foldr .either (.truth false)

theorem interpret_compileOr (read : A→SignType) (ps : List (SignTestFormula A)) :
    interpret read (compileOr ps)=true ↔ ∃ p∈ps,interpret read p=true := by
  induction ps with
  | nil => simp [compileOr,interpret]
  | cons p ps ih =>
    change (interpret read p || interpret read (compileOr ps))=true ↔ _
    simp only [Bool.or_eq_true,ih,List.mem_cons]
    constructor
    · rintro (hp | h)
      · exact ⟨p,Or.inl rfl,hp⟩
      · obtain ⟨q,hq,hq'⟩ := h
        exact ⟨q,Or.inr hq,hq'⟩
    · rintro ⟨q,(rfl | hq),hp⟩
      · exact Or.inl hp
      · exact Or.inr ⟨q,hq,hp⟩

def compileAnd (ps : List (SignTestFormula A)) : SignTestFormula A :=
  ps.foldr .both (.truth true)

theorem interpret_compileAnd (read : A→SignType) (ps : List (SignTestFormula A)) :
    interpret read (compileAnd ps)=true ↔ ∀ p∈ps,interpret read p=true := by
  induction ps with
  | nil => simp [compileAnd,interpret]
  | cons p ps ih =>
    change (interpret read p && interpret read (compileAnd ps))=true ↔ _
    simp [ih]

def atoms : SignTestFormula A→List A
  | .truth _ => []
  | .atom a _ => [a]
  | .both p q | .either p q => atoms p ++ atoms q
  | .neg p => atoms p

theorem interpret_congr {f g : A→SignType} (P : SignTestFormula A)
    (h : ∀ a∈atoms P,f a=g a) : interpret f P=interpret g P := by
  induction P with
  | truth => rfl
  | atom a s => simp [interpret,h a (by simp [atoms])]
  | both p q hp hq =>
    rw [interpret,interpret,hp (fun a ha => h a (List.mem_append_left _ ha)),
      hq (fun a ha => h a (List.mem_append_right _ ha))]
  | either p q hp hq =>
    rw [interpret,interpret,hp (fun a ha => h a (List.mem_append_left _ ha)),
      hq (fun a ha => h a (List.mem_append_right _ ha))]
  | neg p ih => rw [interpret,interpret,ih h]

end SignTestFormula

/-- First-order formulas with integer coefficients. Quantifiers bind the
first variable, so no name generation or decision about real numbers is
required by the syntax or by a transformation of syntax. -/
inductive IntegerRealFormula : ℕ→Type
  | qfree {n} : SignTestFormula (IntegerPolynomialExpr n)→IntegerRealFormula n
  | both {n} : IntegerRealFormula n→IntegerRealFormula n→IntegerRealFormula n
  | neg {n} : IntegerRealFormula n→IntegerRealFormula n
  | ex {n} : IntegerRealFormula (n+1)→IntegerRealFormula n

namespace IntegerRealFormula

noncomputable def holds : {n : ℕ}→(Fin n→ℝ)→IntegerRealFormula n→Prop
  | _, v, .qfree p => p.interpret (fun a => SignType.sign (a.eval v))=true
  | _, v, .both p q => holds v p ∧ holds v q
  | _, v, .neg p => ¬ holds v p
  | _, v, .ex p => ∃ t : ℝ,holds (Fin.cases t v) p

def eliminate (exOne : (n : ℕ)→SignTestFormula (IntegerPolynomialExpr (n+1))→
    SignTestFormula (IntegerPolynomialExpr n)) :
    {n : ℕ}→IntegerRealFormula n→SignTestFormula (IntegerPolynomialExpr n)
  | _, .qfree p => p
  | _, .both p q => .both (eliminate exOne p) (eliminate exOne q)
  | _, .neg p => .neg (eliminate exOne p)
  | n, .ex p => exOne n (eliminate exOne p)

theorem eliminate_correct (exOne : (n : ℕ)→SignTestFormula (IntegerPolynomialExpr (n+1))→
      SignTestFormula (IntegerPolynomialExpr n))
    (correct : ∀ n (p : SignTestFormula (IntegerPolynomialExpr (n+1))) (v : Fin n→ℝ),
      (exOne n p).interpret (fun a => SignType.sign (a.eval v))=true ↔
        ∃ t : ℝ,p.interpret (fun a => SignType.sign (a.eval (Fin.cases t v)))=true)
    {n : ℕ} (p : IntegerRealFormula n) (v : Fin n→ℝ) :
    (eliminate exOne p).interpret (fun a => SignType.sign (a.eval v))=true ↔ holds v p := by
  induction p with
  | qfree p => rfl
  | both p q hp hq => simpa [eliminate,SignTestFormula.interpret,holds,hp,hq]
  | neg p hp => simpa [eliminate,SignTestFormula.interpret,holds,←hp] using
      (Bool.not_eq_true (b:=(eliminate exOne p).interpret (fun a => SignType.sign (a.eval v))))
  | ex p hp => simp only [eliminate,correct,holds,hp]

def decideSentence (exOne : (n : ℕ)→SignTestFormula (IntegerPolynomialExpr (n+1))→
    SignTestFormula (IntegerPolynomialExpr n)) (p : IntegerRealFormula 0) : Bool :=
  (p.eliminate exOne).interpret (fun a => SignType.sign (a.eval (Fin.elim0 : Fin 0→ℤ)))

end IntegerRealFormula

#print axioms SignTestFormula.interpret_congr
#print axioms IntegerRealFormula.eliminate_correct
end VolumePaper.FixedEnd
