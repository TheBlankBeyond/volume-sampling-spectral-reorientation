import VolumePaper.FixedEndFormulaDecisions
import VolumePaper.FixedEndFormulaChartEndpoints
import VolumePaper.FixedEndChartExtension
import VolumePaper.FixedEndChartThreeScales

namespace VolumePaper.FixedEnd
open NamedIntegerTerm NamedRealFormula VolumePaper.Model Finset
open scoped BigOperators Polynomial

private def termPower {V : Type} (x : NamedIntegerTerm V) : ℕ→NamedIntegerTerm V
  | 0 => .c 1
  | k+1 => .mul (termPower x k) x

private theorem value_term_power {V : Type} (v : V→ℝ) (x : NamedIntegerTerm V) (k : ℕ) :
    (termPower x k).value v=(x.value v)^k := by induction k <;> simp_all [termPower,value,pow_succ]

private noncomputable def integerPolynomialAt {V : Type} (p : ℤ[X]) (x : NamedIntegerTerm V) : NamedIntegerTerm V :=
  sumType p.support (fun j => .mul (.c (p.coeff j.val)) (termPower x j.val))

private theorem value_integer_polynomial_at {V : Type} (v : V→ℝ) (p : ℤ[X]) (x : NamedIntegerTerm V) :
    (integerPolynomialAt p x).value v=Polynomial.aeval (x.value v) p := by
  rw [integerPolynomialAt,value_sumType,Polynomial.aeval_def,Polynomial.eval₂_eq_sum,Polynomial.sum]
  simp only [value,value_term_power]
  exact Finset.sum_coe_sort p.support (fun j => (p.coeff j:ℝ)*(x.value v)^j)

/-- A univariate isolating sign description may be substituted for any
coordinate or polynomial expression in a named real formula. -/
noncomputable def IntPolynomialSign.substituteTerm {V : Type} (x : NamedIntegerTerm V) :
    IntPolynomialSign→NamedRealFormula V
  | .lt0 p => less (integerPolynomialAt p x) (.c 0)
  | .eq0 p => equal (integerPolynomialAt p x) (.c 0)
  | .not s => .neg (s.substituteTerm x)
  | .and s t => .both (s.substituteTerm x) (t.substituteTerm x)

theorem IntPolynomialSign.holds_substitute_term {V : Type} (v : V→ℝ) (x : NamedIntegerTerm V) (s : IntPolynomialSign) :
    (s.substituteTerm x).holds v ↔ s.holds (x.value v) := by
  induction s with
  | lt0 p => simp [IntPolynomialSign.substituteTerm,holds_less,value_integer_polynomial_at,value,IntPolynomialSign.holds]
  | eq0 p => simp [IntPolynomialSign.substituteTerm,holds_equal,value_integer_polynomial_at,value,IntPolynomialSign.holds]
  | not s ih => exact not_congr ih
  | and s t ih jh => exact and_congr ih jh

/-- The point fiber obtained by fixing earlier algebraic coordinates is
itself represented by a univariate integer sign formula after elimination. -/
theorem named_algebraic_prefix_fiber (E : OneVariableEliminator) (h : EliminatesOneVariable E) {n : ℕ}
    (P : NamedRealFormula (Fin n)) (j : Fin n) (u : Fin n→ℝ)
    (hu : ∀ i : Fin n,i.val<j.val → IsAlgebraic ℤ (u i)) :
    ∃ S : IntPolynomialSign,∀ t : ℝ,S.holds t ↔ ∃ w : Fin n→ℝ,
      P.holds w ∧ (∀ i : Fin n,i.val<j.val → w i=u i) ∧ w j=t := by
  classical
  let S (i : Fin n) := if hi : i.val<j.val then (integer_sign_formula_isolates_algebraic _ (hu i hi)).choose else .eq0 0
  have spec (i : Fin n) (hi : i.val<j.val) (t : ℝ) : (S i).holds t ↔ t=u i := by
    simp only [S,dif_pos hi]
    exact (integer_sign_formula_isolates_algebraic _ (hu i hi)).choose_spec t
  let A : NamedRealFormula Unit := exOn (Fin n) (
    .both (P.rename Sum.inl) (.both (allFin n (fun i => if i.val<j.val then (S i).substituteTerm (varA i) else .truth true))
      (equal (varA j) (.var (Sum.inr ())))))
  let F : IntegerRealFormula 1 := A.compile (fun _ => 0)
  refine ⟨signTestToUnivariate (F.eliminate E),fun t => ?_⟩
  have main : (signTestToUnivariate (F.eliminate E)).holds t ↔ A.holds (fun _ => t) :=
    (sign_test_univariate_holds _ _).trans ((IntegerRealFormula.eliminate_correct E h F _).trans (compile_correct _ _ _))
  rw [main]
  simp only [A,holds_exOn,NamedRealFormula.holds,holds_rename,holds_allFin,holds_equal,value_varA,value]
  apply exists_congr
  intro w
  have pred : (Sum.elim w (fun _ : Unit => t) ∘ Sum.inl)=w := rfl
  rw [pred]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  apply forall_congr'
  intro i
  by_cases hi : i.val<j.val
  · rw [if_pos hi,IntPolynomialSign.holds_substitute_term,value_varA,spec i hi]
    simp [hi]
  · simp [hi,NamedRealFormula.holds]

theorem algebraic_witness_of_named_formula (E : OneVariableEliminator) (h : EliminatesOneVariable E)
    {n : ℕ} (P : NamedRealFormula (Fin n)) (existsPoint : ∃ w,P.holds w) :
    ∃ w,P.holds w ∧ ∀ i,IsAlgebraic ℤ (w i) :=
  algebraic_vector_of_eliminated_fibers (fun w => P.holds w) existsPoint (named_algebraic_prefix_fiber E h P)

/-- An actual minimizing closed chart for the original finite physical
constant may be chosen with all coordinates real algebraic. -/
theorem chart_algebraic_minimizer_from_elimination (E : OneVariableEliminator) (e : EliminatesOneVariable E)
    {n k : ℕ} (hk : k<n) :
    let H := matchedPositions (Fin.castLEEmb hk.le)
    let p : Fin n := ⟨k,hk⟩
    ∃ w ∈ closedChart H p,IsMinOn (chartRatio H) (closedChart H p) w ∧
      chartRatio H w=C n k ∧ ∀ i,IsAlgebraic ℤ (w i) := by
  let H := matchedPositions (Fin.castLEEmb hk.le)
  let p : Fin n := ⟨k,hk⟩
  let P := chartMinimumFormula H p (fun i => (NamedIntegerTerm.var i : NamedIntegerTerm (Fin n)))
  have hp : p∉H := fun m => (Nat.lt_irrefl _) ((mem_initial_heads _ p).mp m)
  have fit : H.card<n := by simpa only [H,matchedPositions,card_map,card_univ,Fintype.card_fin] using hk
  have interp (w : Fin n→ℝ) : P.holds w ↔ w∈closedChart H p ∧ IsMinOn (chartRatio H) (closedChart H p) w :=
    chart_minimum_formula_holds H p hp fit _ w
  obtain ⟨w,wm,mn,value⟩ := chart_attains_physical_infimum hk
  obtain ⟨z,zp,alg⟩ := algebraic_witness_of_named_formula E e P ⟨w,(interp w).mpr ⟨wm,mn⟩⟩
  have ⟨zm,low⟩ := (interp z).mp zp
  exact ⟨z,zm,low,(le_antisymm (low wm) (mn zm)).trans value,alg⟩

/-- The actual minimizing positive spectra share one diverging scale and one
vanishing scale. Every remaining positive coordinate is fixed and algebraic. -/
theorem chart_three_scale_minimizer_from_elimination (E : OneVariableEliminator) (e : EliminatesOneVariable E)
    {n k : ℕ} (hk : k<n) :
    let H := matchedPositions (Fin.castLEEmb hk.le)
    let p : Fin n := ⟨k,hk⟩
    ∃ w∈closedChart H p,(∀ i,IsAlgebraic ℤ (w i)) ∧
      (∀ t>0,∀ i,0<chartThreeScale H w t i) ∧
      Filter.Tendsto (fun t => rho (chartThreeScale H w t) k) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (C n k)) ∧
      (∀ i,w i=0 → ∀ t,chartThreeScale H w t i=if i∈H then t⁻¹ else t) ∧
      (∀ i,w i≠0 → ∃ z : ℝ,0<z ∧ IsAlgebraic ℤ z ∧ ∀ t,chartThreeScale H w t i=z) := by
  let H := matchedPositions (Fin.castLEEmb hk.le)
  let p : Fin n := ⟨k,hk⟩
  have hp : p∉H := fun m => (Nat.lt_irrefl _) ((mem_initial_heads _ p).mp m)
  have card : H.card=k := by simp [H,matchedPositions]
  obtain ⟨w,wm,_,value,alg⟩ := chart_algebraic_minimizer_from_elimination E e hk
  have lim := chart_three_scale_limit H p hp (by simpa only [card] using hk) w wm
  refine ⟨w,wm,alg,lim.1,?_,?_,?_⟩
  · have vv : chartRatio H w=C n k := value
    simpa only [card,vv] using lim.2
  · intro i zero t
    simp [chartThreeScale,zero]
  · intro i nz
    refine ⟨chartThreeScale H w 1 i,lim.1 _ one_pos i,chart_three_scale_algebraic_middle H w alg 1 i nz,?_⟩
    intro t
    simp [chartThreeScale,nz,H]

end VolumePaper.FixedEnd

