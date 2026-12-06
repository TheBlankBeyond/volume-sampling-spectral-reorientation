import VolumePaper.FixedEndFiniteSignTables
import Mathlib.Logic.Equiv.Fin.Basic

namespace VolumePaper.FixedEnd.Elimination

/-- A computable, canonical indexing of the exponent profiles in the
root-sign count. Each coordinate has three possible exponents. -/
def splitProfile (a : ℕ) : (Fin (a+1)→Fin 3)≃Fin 3 × (Fin a→Fin 3) where
  toFun f := ⟨f 0,fun i => f i.succ⟩
  invFun f := Fin.cases f.1 f.2
  left_inv f := funext fun i => Fin.cases rfl (fun _ => rfl) i
  right_inv f := Prod.ext rfl (funext fun _ => rfl)

def ternaryProfileEquiv : (a : ℕ)→((Fin a→Fin 3)≃Fin (3^a))
  | 0 => ⟨fun _ => 0,fun _ => Fin.elim0,fun f => funext fun i => i.elim0,
      fun i => by apply Fin.ext; have h := i.isLt; norm_num at h ⊢ <;> omega⟩
  | a+1 =>
    (splitProfile a).trans
      ((Equiv.prodCongr (.refl (Fin 3)) (ternaryProfileEquiv a)).trans
        (finProdFinEquiv.trans (finCongr (by rw [pow_succ,mul_comm]))))

namespace SignCircuit
open SignTestFormula

def indexedTruthTable {A : Type*} (n : ℕ) (atoms : Fin n→A)
    (accept : (Fin n→SignType)→Bool) : SignTestFormula A :=
  truthTable (List.ofFn atoms) (fun sign => accept (fun i => sign (Fin.cast (by simp) i)))

theorem interpret_indexedTruthTable {A : Type*} (n : ℕ) (atoms : Fin n→A)
    (accept : (Fin n→SignType)→Bool) (s : A→SignType) :
    (indexedTruthTable n atoms accept).interpret s=accept (fun i => s (atoms i)) := by
  unfold indexedTruthTable
  rw [interpret_truthTable]
  congr 1
  funext i
  simp

end SignCircuit
end VolumePaper.FixedEnd.Elimination
