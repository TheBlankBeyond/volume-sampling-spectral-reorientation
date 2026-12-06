import VolumePaper.FixedEndFirstOrderSyntax

namespace VolumePaper.FixedEnd
namespace SignTestFormula

variable {A S : Type*}

/-- Executable enumeration of all finite assignments from a list of
allowed coordinate values. -/
def assignments (values : List S) : (n : ℕ)→List (Fin n→S)
  | 0 => [Fin.elim0]
  | n+1 => values.flatMap (fun h => (assignments values n).map (fun t => Fin.cases h t))

theorem mem_assignments (values : List S) {n : ℕ} (f : Fin n→S) :
    f∈assignments values n ↔ ∀ i,f i∈values := by
  induction n with
  | zero =>
    have e : f=Fin.elim0 := funext fun i => i.elim0
    simp [assignments,e]
  | succ n ih =>
    rw [assignments,List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,h⟩
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      exact Fin.cases ha (ih _ |>.mp ht)
    · intro h
      refine ⟨f 0,h 0,List.mem_map.mpr ⟨fun i => f i.succ,ih _ |>.mpr (fun i => h i.succ),?_⟩⟩
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

def allSigns (n : ℕ) : List (Fin n→SignType) :=
  assignments [.neg,.zero,.pos] n

theorem allSigns_complete {n : ℕ} (f : Fin n→SignType) : f∈allSigns n := by
  apply (mem_assignments _ _).mpr
  intro i
  cases f i <;> simp

/-- Compile an arbitrary finite Boolean truth table into polynomial
sign tests. Duplicate atoms are allowed and need no equality test. -/
def truthTable (atoms : List A) (accept : (Fin atoms.length→SignType)→Bool) :
    SignTestFormula A :=
  compileOr <| ((allSigns atoms.length).filter accept).map fun data =>
    compileAnd <| List.ofFn fun i => .atom (atoms.get i) (data i)

theorem interpret_truthTable (atoms : List A) (accept : (Fin atoms.length→SignType)→Bool)
    (observe : A→SignType) :
    interpret observe (truthTable atoms accept)=accept (fun i => observe (atoms.get i)) := by
  apply Bool.eq_iff_iff.mpr
  rw [truthTable,interpret_compileOr]
  constructor
  · rintro ⟨clause,hi,hclause⟩
    obtain ⟨data,hd,rfl⟩ := List.mem_map.mp hi
    have acc := (List.mem_filter.mp hd).2
    have eq : (fun i => observe (atoms.get i))=data := by
      funext i
      have hh := (interpret_compileAnd _ _).mp hclause (.atom (atoms.get i) (data i))
        (List.mem_ofFn.mpr ⟨i,rfl⟩)
      simpa only [interpret,decide_eq_true_eq] using hh
    rwa [eq]
  · intro acc
    let data : Fin atoms.length→SignType := fun i => observe (atoms.get i)
    refine ⟨_,List.mem_map.mpr ⟨data,List.mem_filter.mpr ⟨allSigns_complete data,acc⟩,rfl⟩,?_⟩
    apply (interpret_compileAnd _ _).mpr
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    simp [interpret,data]

end SignTestFormula

#print axioms SignTestFormula.interpret_truthTable
end VolumePaper.FixedEnd
