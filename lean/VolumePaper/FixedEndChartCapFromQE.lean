import VolumePaper.FixedEndFormulaChartCap
import VolumePaper.FixedEndFormulaDecisions
import VolumePaper.FixedEndEffectiveAlgorithm

namespace VolumePaper.FixedEnd
open Finset Set VolumePaper.Model

def chartCapTest {n : ℕ} (E : OneVariableEliminator) (H : Finset (Fin n)) (p : Fin n)
    (num : ℤ) (den h : ℕ) : Bool :=
  !(IntegerRealFormula.decideSentence E (chartCapFailureSentence H p num den h))

theorem chart_cap_test_correct {n : ℕ} (E : OneVariableEliminator)
    (he : EliminatesOneVariable E) (H : Finset (Fin n)) (p : Fin n) (hp : p∉H)
    (hn : H.card<n) (num : ℤ) (den h : ℕ) (dp : 0<den) :
    chartCapTest E H p num den h=true ↔
      ∀ w∈closedChart H p,∀ z∈closedChart H p,
        (∀ i,|w i-z i|≤(2:ℝ)⁻¹^h) → |chartRatio H w-chartRatio H z|<(num:ℝ)/den := by
  have false_iff : chartCapTest E H p num den h=true ↔
      ¬ (chartCapFailureFormula (V:=Empty) H p num den h).holds Empty.elim := by
    unfold chartCapTest chartCapFailureSentence
    have q := (integer_sentence_decision E he _).trans
      (NamedRealFormula.compile_correct (chartCapFailureFormula (V:=Empty) H p num den h)
        Empty.elim (Fin.elim0 : Fin 0→ℝ))
    have e : (fun y : Empty => (Fin.elim0 : Fin 0→ℝ) (y.elim))=(Empty.elim : Empty→ℝ) :=
      funext fun y => y.elim
    rw [e] at q
    have truth (b : Bool) : (!b)=true ↔ ¬b=true := by cases b <;> simp
    exact (truth _).trans (not_congr q)
  rw [false_iff,chart_cap_failure_formula_holds H p hp hn num den h dp Empty.elim]
  push Not
  rfl

theorem chart_cap_test_eventually_accepts {n : ℕ} (E : OneVariableEliminator)
    (he : EliminatesOneVariable E) (H : Finset (Fin n)) (p : Fin n) (hp : p∉H)
    (hn : H.card<n) (num : ℤ) (np : 0<num) (den : ℕ) (dp : 0<den) :
    ∃ h,chartCapTest E H p num den h=true := by
  have ep : 0<(num:ℝ)/den := div_pos (by exact_mod_cast np) (by exact_mod_cast dp)
  obtain ⟨h,g⟩ := chart_dyadic_uniform_tolerance H p (chartRatio H)
    (chart_ratio_continuous H p hp hn) ep
  exact ⟨h,(chart_cap_test_correct E he H p hp hn num den h dp).mpr g⟩

def chartCapFromQE {n : ℕ} (E : OneVariableEliminator)
    (he : EliminatesOneVariable E) (H : Finset (Fin n)) (p : Fin n) (hp : p∉H)
    (hn : H.card<n) (num : ℤ) (np : 0<num) (den : ℕ) (dp : 0<den) : ℕ :=
  firstAcceptedDimension (chartCapTest E H p num den)
    (chart_cap_test_eventually_accepts E he H p hp hn num np den dp)

theorem chart_cap_from_qe_spec {n : ℕ} (E : OneVariableEliminator)
    (he : EliminatesOneVariable E) (H : Finset (Fin n)) (p : Fin n) (hp : p∉H)
    (hn : H.card<n) (num : ℤ) (np : 0<num) (den : ℕ) (dp : 0<den) :
    let h := chartCapFromQE E he H p hp hn num np den dp
    ∀ w∈closedChart H p,∀ z∈closedChart H p,
      (∀ i,|w i-z i|≤(2:ℝ)⁻¹^h) → |chartRatio H w-chartRatio H z|<(num:ℝ)/den := by
  apply (chart_cap_test_correct E he H p hp hn num _ _ dp).mp
  exact Nat.find_spec (chart_cap_test_eventually_accepts E he H p hp hn num np den dp)

#print axioms chart_cap_from_qe_spec
end VolumePaper.FixedEnd
