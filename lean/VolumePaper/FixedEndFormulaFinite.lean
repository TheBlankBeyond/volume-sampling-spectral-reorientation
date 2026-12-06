import VolumePaper.FixedEndFormulaMatrix
import Mathlib.Logic.Equiv.Finset
import Mathlib.Logic.Equiv.Fin.Basic

namespace VolumePaper.FixedEnd
open Finset
open scoped BigOperators

namespace NamedIntegerTerm
variable {V A : Type}

def sumType (A : Type) [Fintype A] [Encodable A] (f : A→NamedIntegerTerm V) : NamedIntegerTerm V :=
  sum (Fintype.card A) (fun i => f (Encodable.fintypeEquivFin.symm i))

theorem value_sumType {K : Type*} [CommRing K] (v : V→K) [Fintype A] [Encodable A] (f : A→NamedIntegerTerm V) :
    (sumType A f).value v=∑ i,(f i).value v := by
  rw [sumType,value_sum]
  exact Encodable.fintypeEquivFin.symm.sum_comp (fun i => (f i).value v)

def prod (d : ℕ) (f : Fin d→NamedIntegerTerm V) : NamedIntegerTerm V :=
  (List.ofFn f).foldr mul (.c 1)

theorem value_prod {K : Type*} [CommRing K] (v : V→K) (d : ℕ) (f : Fin d→NamedIntegerTerm V) :
    (prod d f).value v=∏ j,(f j).value v := by
  have h (l : List (NamedIntegerTerm V)) :
      (l.foldr NamedIntegerTerm.mul (NamedIntegerTerm.c 1)).value v=(l.map (value v)).prod := by
    induction l with
    | nil => simp [value]
    | cons x t ih => simp [value,ih]
  rw [prod,h,List.map_ofFn,List.prod_ofFn]
  rfl

def prodType (A : Type) [Fintype A] [Encodable A] (f : A→NamedIntegerTerm V) : NamedIntegerTerm V :=
  prod (Fintype.card A) (fun i => f (Encodable.fintypeEquivFin.symm i))

theorem value_prodType {K : Type*} [CommRing K] (v : V→K) [Fintype A] [Encodable A] (f : A→NamedIntegerTerm V) :
    (prodType A f).value v=∏ i,(f i).value v := by
  rw [prodType,value_prod]
  exact Encodable.fintypeEquivFin.symm.prod_comp (fun i => (f i).value v)

def up {A : Type} (x : NamedIntegerTerm V) : NamedIntegerTerm (A⊕V) := x.rename Sum.inr
def varA {A : Type} (j : A) : NamedIntegerTerm (A⊕V) := .var (.inl j)

@[simp] theorem value_up {K : Type*} [CommRing K] {A : Type} (a : A→K) (v : V→K) (p : NamedIntegerTerm V) :
    p.up.value (Sum.elim a v)=p.value v := by simp [up,value_rename]
@[simp] theorem value_varA {K : Type*} [CommRing K] {A : Type} (a : A→K) (v : V→K) (j : A) :
    (varA j).value (Sum.elim a v)=a j := rfl

end NamedIntegerTerm

namespace NamedRealFormula
variable {V W A : Type}

def rename : {V W : Type}→(V→W)→NamedRealFormula V→NamedRealFormula W
  | _,_,_,.truth b => .truth b
  | _,_,f,.sign t s => .sign (t.rename f) s
  | _,_,f,.neg p => .neg (rename f p)
  | _,_,f,.both p q => .both (rename f p) (rename f q)
  | _,_,f,.vecEx d p => .vecEx d (rename (Sum.map id f) p)

theorem holds_rename {V W : Type} (p : NamedRealFormula V) (f : V→W) (v : W→ℝ) :
    holds v (rename f p) ↔ holds (v ∘ f) p := by
  induction p generalizing W with
  | truth b => rfl
  | sign t s => simp [rename,holds,NamedIntegerTerm.value_rename,Function.comp_def]
  | neg p hp => exact not_congr (hp f v)
  | both p q hp hq => exact and_congr (hp f v) (hq f v)
  | vecEx d p hp =>
    simp only [rename,holds]
    apply exists_congr
    intro w
    rw [hp]
    have e : (Sum.elim w v ∘ Sum.map (id : Fin d→Fin d) f)=Sum.elim w (v ∘ f) := by
      funext i
      cases i <;> rfl
    rw [e]

def exOn (A : Type) [Fintype A] [Encodable A] (p : NamedRealFormula (A⊕V)) : NamedRealFormula V :=
  .vecEx (Fintype.card A) (p.rename (Sum.map Encodable.fintypeEquivFin id))
def allOn (A : Type) [Fintype A] [Encodable A] (p : NamedRealFormula (A⊕V)) : NamedRealFormula V :=
  .neg (exOn A (.neg p))

@[simp] theorem holds_exOn (v : V→ℝ) [Fintype A] [Encodable A] (p : NamedRealFormula (A⊕V)) :
    holds v (exOn A p) ↔ ∃ a : A→ℝ,holds (Sum.elim a v) p := by
  simp only [exOn,holds,holds_rename]
  let e : A≃Fin (Fintype.card A) := Encodable.fintypeEquivFin
  have h (w : Fin (Fintype.card A)→ℝ) :
      (Sum.elim w v ∘ Sum.map e id)=Sum.elim (w ∘ e) v := by funext j; cases j <;> rfl
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w ∘ e,by simpa only [←h] using hw⟩
  · rintro ⟨a,ha⟩
    refine ⟨a ∘ e.symm,?_⟩
    change holds (Sum.elim (a ∘ e.symm) v ∘ Sum.map e id) p
    rw [h]
    simpa [Function.comp_def] using ha

@[simp] theorem holds_allOn (v : V→ℝ) [Fintype A] [Encodable A] (p : NamedRealFormula (A⊕V)) :
    holds v (allOn A p) ↔ ∀ a : A→ℝ,holds (Sum.elim a v) p := by simp [allOn,holds]

def allType (A : Type) [Fintype A] [Encodable A] (p : A→NamedRealFormula V) : NamedRealFormula V :=
  allList (Encodable.sortedUniv A) p
def anyType (A : Type) [Fintype A] [Encodable A] (p : A→NamedRealFormula V) : NamedRealFormula V :=
  anyList (Encodable.sortedUniv A) p

@[simp] theorem holds_allType (v : V→ℝ) [Fintype A] [Encodable A] (p : A→NamedRealFormula V) :
    holds v (allType A p) ↔ ∀ a,holds v (p a) := by simp [allType]
@[simp] theorem holds_anyType (v : V→ℝ) [Fintype A] [Encodable A] (p : A→NamedRealFormula V) :
    holds v (anyType A p) ↔ ∃ a,holds v (p a) := by simp [anyType]

end NamedRealFormula
end VolumePaper.FixedEnd

