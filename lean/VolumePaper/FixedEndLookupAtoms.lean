import VolumePaper.FixedEndFiniteSignTables

namespace VolumePaper.FixedEnd

deriving instance DecidableEq for IntegerPolynomialExpr

namespace SignTestFormula
variable {A : Type*} [DecidableEq A]

def assignedObservation (atoms : List A) (σ : Fin atoms.length→SignType) (a : A) : SignType :=
  if h : (atoms.findIdx fun b => decide (b=a))<atoms.length then σ ⟨_,h⟩ else 0

theorem assigned_observation_correct (atoms : List A) (σ : Fin atoms.length→SignType)
    (read : A→SignType) (compatible : ∀ i,read (atoms.get i)=σ i) (a : A) (ha : a∈atoms) :
    assignedObservation atoms σ a=read a := by
  let p : A→Bool := fun b => decide (b=a)
  have pos : atoms.findIdx p < atoms.length := List.findIdx_lt_length_of_exists ⟨a,ha,by simp [p]⟩
  unfold assignedObservation
  rw [dif_pos (show atoms.findIdx p<atoms.length from pos),←compatible]
  congr 1
  have h : p (atoms.get ⟨atoms.findIdx p,pos⟩) := List.findIdx_getElem
  simpa only [p,decide_eq_true_eq] using h

theorem formula_assigned_observations {F : SignTestFormula A} (σ : Fin (atoms F).length→SignType)
    (read : A→SignType) (compatible : ∀ i,read ((atoms F).get i)=σ i) :
    F.interpret (assignedObservation (atoms F) σ)=F.interpret read :=
  F.interpret_congr fun a ha => assigned_observation_correct _ _ _ compatible a ha

end SignTestFormula
end VolumePaper.FixedEnd
