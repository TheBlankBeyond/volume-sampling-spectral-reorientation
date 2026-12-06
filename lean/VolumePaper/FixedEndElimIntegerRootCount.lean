import VolumePaper.FixedEndElimRootCount
import VolumePaper.FixedEndFiniteSignTables

namespace VolumePaper.FixedEnd.Elimination
open Polynomial Finset
open scoped BigOperators

/-- Twice the coefficients of the univariate sign indicator. All
arithmetic in the decision truth table is integral. -/
def integerSignWeight (s : SignType) (e : Fin 3) : ℤ :=
  match s with
  | .zero => ![2,0,-2] e
  | .pos => ![0,1,1] e
  | .neg => ![0,-1,1] e

theorem integer_sign_weight_eq (s : SignType) (e : Fin 3) :
    (integerSignWeight s e:ℝ)=2*signCoefficient s e := by
  cases s <;> fin_cases e <;> norm_num [integerSignWeight,signCoefficient,
    Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]

def integerRootAcceptance {a : ℕ} (σ : Fin a→SignType) (t : (Fin a→Fin 3)→ℤ) : Bool :=
  decide (0<∑ e : Fin a→Fin 3,(∏ i,integerSignWeight (σ i) (e i))*t e)

theorem integer_root_acceptance_correct {a : ℕ} (P : ℝ[X]) (hp : P≠0) (Q : Fin a→ℝ[X])
    (σ : Fin a→SignType) (t : (Fin a→Fin 3)→ℤ)
    (ht : ∀ e,(t e:ℝ)=tarskiQuery P (∏ i,(Q i)^(e i).val)) :
    integerRootAcceptance σ t=true ↔ ∃ x : ℝ,P.eval x=0 ∧
      ∀ i,SignType.sign ((Q i).eval x)=σ i := by
  rw [integerRootAcceptance,decide_eq_true_eq,exists_root_sign_pattern_iff hp Q σ]
  let I : ℤ := ∑ e : Fin a→Fin 3,(∏ i,integerSignWeight (σ i) (e i))*t e
  have real : (I:ℝ)=(2:ℝ)^a*(∑ e : Fin a→Fin 3,(∏ i,signCoefficient (σ i) (e i))*
      tarskiQuery P (∏ i,(Q i)^(e i).val)) := by
    dsimp [I]
    push_cast
    simp only [integer_sign_weight_eq,ht,prod_mul_distrib,prod_const,Finset.card_univ,
      Fintype.card_fin,mul_sum,mul_assoc]
  change 0<I ↔ _
  rw [←Int.cast_pos (R:=ℝ),real,mul_pos_iff_of_pos_left (by positivity)]
  have H {s t : Finset (Fin a→Fin 3)} (hs : ∀ x,x∈s) (ht : ∀ x,x∈t) : s=t :=
    Finset.ext fun x => iff_of_true (hs x) (ht x)
  have sums (s u : Finset (Fin a→Fin 3)) (hs : ∀ x,x∈s) (hu : ∀ x,x∈u) :
      (0<∑ e∈s,(∏ i,signCoefficient (σ i) (e i))*tarskiQuery P (∏ i,(Q i)^(e i).val)) ↔
        (0<∑ e∈u,(∏ i,signCoefficient (σ i) (e i))*tarskiQuery P (∏ i,(Q i)^(e i).val)) := by
    rw [H hs hu]
  exact sums _ _ (fun x => mem_univ x) (fun x =>
    @Finset.mem_univ _ (@Pi.instFintype (Fin a) (fun _ => Fin 3)
      (fun i j => Classical.propDecidable (i=j)) (Fin.fintype a) (fun _ => Fin.fintype 3)) x)

end VolumePaper.FixedEnd.Elimination
