import VolumePaper.FixedEndEliminateIntegerVariable
import VolumePaper.FixedEndEffectiveFromQE
import VolumePaper.FixedEndFormulaAlgebraicFibers
import VolumePaper.FixedEndChartPhysicalCapFromQE

namespace VolumePaper.FixedEnd
open VolumePaper.Model Finset Set

def computeFixedCountApproximation {k p q : ℕ} (hk : 0<k) (hp : 0<p) (hq : 0<q) :
    FixedCountApproximation :=
  fixedCountApproximationFromQE Elimination.eliminateIntegerVariable
    Elimination.eliminate_integer_variable_correct hk hp hq

/-- Corollary 11.2, with the genuine finite polynomial decision
procedure instantiated and all four rational names executable. -/
theorem fixed_count_effective {k p q : ℕ} (hk : 0<k) (hp : 0<p) (hq : 0<q) :
    let a := computeFixedCountApproximation hk hp hq
    let G := directInfimum k (Set.Iic a.directRank)
    let H := inverseInfimum k (Set.Iic a.inverseRank)
    IsAlgebraic ℤ G ∧ IsAlgebraic ℤ H ∧
    (∀ N≥a.dimension, |C N k-G|<(p:ℝ)/q ∧ |C N (N-k)-H|<(p:ℝ)/q) ∧
    |directInfimum k Set.univ-(a.values.1.1:ℝ)|<(p:ℝ)/q ∧
    |inverseInfimum k Set.univ-(a.values.1.2:ℝ)|<(p:ℝ)/q ∧
    |allDimensionInfimum k (fun N => C N k)-(a.values.2.1:ℝ)|<(p:ℝ)/q ∧
    |allDimensionInfimum k (fun N => C N (N-k))-(a.values.2.2:ℝ)|<(p:ℝ)/q :=
  fixed_count_effective_from_qe Elimination.eliminateIntegerVariable
    Elimination.eliminate_integer_variable_correct hk hp hq

theorem finite_physical_constants_algebraic {n k : ℕ} (hk : k<n) : IsAlgebraic ℤ (C n k) :=
  finite_physical_algebraic_from_elimination Elimination.eliminateIntegerVariable
    Elimination.eliminate_integer_variable_correct hk

def computePhysicalChartCap {n k : ℕ} (hk : k<n) (num : ℤ) (np : 0<num) (den : ℕ)
    (dp : 0<den) : ℕ :=
  physicalChartCapFromQE Elimination.eliminateIntegerVariable
    Elimination.eliminate_integer_variable_correct hk num np den dp

theorem computed_physical_chart_cap {n k : ℕ} (hk : k<n) (num : ℤ) (np : 0<num)
    (den : ℕ) (dp : 0<den) :
    let h := computePhysicalChartCap hk num np den dp
    ∀ (v : Fin n→ℝ), (∀ i,0<v i) → Antitone v →
      ∃ t : Fin n→ℝ,(∀ i,0<t i) ∧ |rho t k-rho v k|<(num:ℝ)/den ∧
        ∀ i : ℕ,∀ hn : i+1<n,
          t ⟨i+1,hn⟩/t ⟨i,by omega⟩=max ((2:ℝ)⁻¹^h) (v ⟨i+1,hn⟩/v ⟨i,by omega⟩) :=
  physical_chart_cap_from_qe_spec Elimination.eliminateIntegerVariable
    Elimination.eliminate_integer_variable_correct hk num np den dp

theorem algebraic_three_scale_minimizer {n k : ℕ} (hk : k<n) :
    let H := matchedPositions (Fin.castLEEmb hk.le)
    let p : Fin n := ⟨k,hk⟩
    ∃ w∈closedChart H p,(∀ i,IsAlgebraic ℤ (w i)) ∧
      (∀ t>0,∀ i,0<chartThreeScale H w t i) ∧
      Filter.Tendsto (fun t => rho (chartThreeScale H w t) k) (nhdsWithin (0:ℝ) (Set.Ioi 0)) (nhds (C n k)) ∧
      (∀ i,w i=0 → ∀ t,chartThreeScale H w t i=if i∈H then t⁻¹ else t) ∧
      (∀ i,w i≠0 → ∃ z : ℝ,0<z ∧ IsAlgebraic ℤ z ∧ ∀ t,chartThreeScale H w t i=z) :=
  chart_three_scale_minimizer_from_elimination Elimination.eliminateIntegerVariable
    Elimination.eliminate_integer_variable_correct hk

#print axioms fixed_count_effective
#print axioms finite_physical_constants_algebraic
#print axioms computed_physical_chart_cap
#print axioms algebraic_three_scale_minimizer
end VolumePaper.FixedEnd
