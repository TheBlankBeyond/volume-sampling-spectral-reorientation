import VolumePaper.FixedEndFormulaPhysical
import VolumePaper.FixedEndChartBoundaryPredicate

namespace VolumePaper.FixedEnd
open Finset Set NamedIntegerTerm NamedRealFormula

def closedChartFormula {V : Type} {n : ℕ} (H : Finset (Fin n)) (p : Fin n)
    (w : Fin n→NamedIntegerTerm V) : NamedRealFormula V :=
  (equal (w p) (.c 1)).both
    ((allFin n fun i => (le (.c 0) (w i)).both (le (w i) (.c 1))).both
    (allFin n fun i => allFin n fun j =>
      if i≤j then
        if i∈H ∧ j∈H then le (w i) (w j)
        else if i∉H ∧ j∉H then le (w j) (w i)
        else .truth true
      else .truth true))

theorem closed_chart_formula_holds {V : Type} {n : ℕ} (H : Finset (Fin n)) (p : Fin n)
    (w : Fin n→NamedIntegerTerm V) (v : V→ℝ) :
    (closedChartFormula H p w).holds v ↔ (fun i => (w i).value v)∈closedChart H p := by
  simp only [closedChartFormula,NamedRealFormula.holds,holds_equal,holds_le,holds_allFin,
    NamedIntegerTerm.value,closedChart,Set.mem_setOf_eq,Set.mem_Icc,Pi.zero_apply,Pi.one_apply,
    Int.cast_zero,Int.cast_one]
  constructor
  · rintro ⟨pin,vals,ord⟩
    refine ⟨⟨fun i => (vals i).1,fun i => (vals i).2⟩,pin,?_,?_⟩
    · intro i j hi hj ij
      simpa only [if_pos ij,if_pos (And.intro hi hj),holds_le] using ord i j
    · intro i j hi hj ij
      simpa only [if_pos ij,if_neg (show ¬(i∈H ∧ j∈H) from fun a => hi a.1),
        if_pos (And.intro hi hj),holds_le] using ord i j
  · rintro ⟨⟨lo,hi⟩,pin,heads,tails⟩
    refine ⟨pin,fun i => ⟨lo i,hi i⟩,?_⟩
    intro i j
    by_cases ij : i≤j
    · simp only [if_pos ij]
      split
      · rename_i a
        exact (holds_le _ _ _).mpr (heads i j a.1 a.2 ij)
      · split
        · rename_i a
          exact (holds_le _ _ _).mpr (tails i j a.1 a.2 ij)
        · simp [NamedRealFormula.holds]
    · simp [ij,NamedRealFormula.holds]

def chartGraphFormula {V : Type} {n : ℕ} (H : Finset (Fin n))
    (w : Fin n→NamedIntegerTerm V) (b : NamedIntegerTerm V) : NamedRealFormula V :=
  (chartSuperlevelFormula H w b).both
   (vecAll 1 ((less b.lift (bound 0)).impl
     (.neg (chartSuperlevelFormula H (fun i => (w i).lift) (bound 0)))))

theorem chart_graph_formula_holds {V : Type} {n : ℕ} (H : Finset (Fin n)) (p : Fin n)
    (hp : p∉H) (hn : H.card<n) (w : Fin n→NamedIntegerTerm V) (b : NamedIntegerTerm V)
    (v : V→ℝ) (hw : (fun i => (w i).value v)∈closedChart H p) :
    (chartGraphFormula H w b).holds v ↔ (b.value v)=chartRatio H (fun i => (w i).value v) := by
  let W := fun i => (w i).value v
  have S (c : ℝ) : finitePhysicalSuperlevel H (fun i => (w i).value v) c ↔ c≤chartRatio H W :=
    (finite_physical_superlevel_iff _ _ _).trans
      (chart_polynomial_superlevel_exact H p hp hn W hw c).symm
  simp only [chartGraphFormula,NamedRealFormula.holds,holds_vecAll,holds_impl,holds_less,
    chart_superlevel_formula_holds,NamedIntegerTerm.lift,value_rename,Sum.elim_inr,bound,
    NamedIntegerTerm.value,Sum.elim_inl,S]
  constructor
  · rintro ⟨lo,hi⟩
    apply le_antisymm lo
    by_contra! z
    exact hi (fun _ => chartRatio H W) z le_rfl
  · intro eq
    exact ⟨eq.le,fun z h => not_le.mpr (eq ▸ h)⟩

def chartMinimumFormula {V : Type} {n : ℕ} (H : Finset (Fin n)) (p : Fin n)
    (w : Fin n→NamedIntegerTerm V) : NamedRealFormula V :=
  (closedChartFormula H p w).both (.vecEx 1
     ((chartGraphFormula H (fun i => (w i).lift) (bound 0)).both
       (vecAll n ((closedChartFormula H p bound).impl
         (chartSuperlevelFormula H bound ((bound (0 : Fin 1)).lift))))))

theorem chart_minimum_formula_holds {V : Type} {n : ℕ} (H : Finset (Fin n)) (p : Fin n)
    (hp : p∉H) (hn : H.card<n) (w : Fin n→NamedIntegerTerm V) (v : V→ℝ) :
    (chartMinimumFormula H p w).holds v ↔
      (fun i => (w i).value v)∈closedChart H p ∧
      IsMinOn (chartRatio H) (closedChart H p) (fun i => (w i).value v) := by
  simp only [chartMinimumFormula,NamedRealFormula.holds,closed_chart_formula_holds,
    holds_vecAll,holds_impl]
  apply and_congr_right
  intro wm
  let W := fun i => (w i).value v
  have r (z : Fin 1→ℝ) : (fun i => ((w i).lift).value (Sum.elim z v))=W := by
    funext i
    simp [W,NamedIntegerTerm.lift,value_rename]
  have g (z : Fin 1→ℝ) := chart_graph_formula_holds H p hp hn
    (fun i => (w i).lift) (bound (0 : Fin 1)) (Sum.elim z v) (by rw [r]; exact wm)
  constructor
  · rintro ⟨z,h,all⟩ t ht
    have hz := (g z).mp h
    rw [r] at hz
    change z 0=chartRatio H W at hz
    have pp := (chart_superlevel_formula_holds _ _ _ _).mp (all t ht)
    apply (chart_polynomial_superlevel_exact H p hp hn t ht _).mpr
    rw [←hz]
    exact (finite_physical_superlevel_iff _ _ _).mp pp
  · intro m
    let z : Fin 1→ℝ := fun _ => chartRatio H W
    refine ⟨z,(g z).mpr ?_,fun t ht => (chart_superlevel_formula_holds _ _ _ _).mpr ?_⟩
    · rw [r]
      rfl
    · exact (finite_physical_superlevel_iff _ _ _).mpr
        ((chart_polynomial_superlevel_exact H p hp hn t ht _).mp (m ht))

#print axioms chart_minimum_formula_holds
end VolumePaper.FixedEnd
