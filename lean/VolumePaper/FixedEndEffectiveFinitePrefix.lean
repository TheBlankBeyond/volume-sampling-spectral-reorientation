import VolumePaper.FixedEndChartClosedPredicate
import VolumePaper.FixedEndChartPolynomials
import VolumePaper.UniversalInfimum
import VolumePaper.MatchedOrbit
import Mathlib.Algebra.MvPolynomial.Rename

namespace VolumePaper.FixedEnd
open Matrix Finset MvPolynomial VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- The extra variable is the ratio threshold. Nonnegative values encode a
single selected subset in the full physical superlevel test. -/
def physicalScorePolynomial {n : ℕ} (H I : Finset (Fin n)) : MvPolynomial (Option (ChartVariable n)) ℤ :=
  let lift := MvPolynomial.rename (some : ChartVariable n → Option (ChartVariable n))
  lift (chartCoefficientPolynomial H H.card) * (∑ j∈Iᶜ,lift (chartPrincipalPolynomial H (insert j I))) -
    X none * ((H.card:ℤ)+1 : MvPolynomial (Option (ChartVariable n)) ℤ) *
      lift (chartCoefficientPolynomial H (H.card+1)) * lift (chartPrincipalPolynomial H I)

def physicalScoreEvaluation {n : ℕ} (w : Fin n→ℝ) (O : Square n) (c : ℝ) :=
  eval₂Hom (Int.castRingHom ℝ) (fun v : Option (ChartVariable n) => v.elim c (chartEnv w O))

theorem physical_score_polynomial_iff {n : ℕ} (H I : Finset (Fin n)) (w : Fin n→ℝ) (O : Square n) (c : ℝ) :
    0≤physicalScoreEvaluation w O c (physicalScorePolynomial H I) ↔
      c*((H.card:ℝ)+1)*chartCoefficient H w (H.card+1)*chartPrincipal H I w O≤
        chartCoefficient H w H.card*chartExtensionSum H I w O := by
  have L (p : MvPolynomial (ChartVariable n) ℤ) :
      physicalScoreEvaluation w O c (rename some p)=eval₂Hom (Int.castRingHom ℝ) (chartEnv w O) p := by
    rw [physicalScoreEvaluation,eval₂Hom_rename]
    rfl
  simp only [physicalScorePolynomial,map_sub,map_mul,map_sum,L,eval_chart_coefficients,eval_chart_principal,
    map_add,map_one,map_intCast,chartExtensionSum]
  have xx : physicalScoreEvaluation w O c (X none)=c := eval₂Hom_X' _ _ _
  simp only [xx,Int.cast_natCast,sub_nonneg]

/-- This polynomial predicate also represents the unmodified chart
superlevel condition on singular faces, whether or not a score is finite. -/
def finitePhysicalSuperlevel {n : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ) (c : ℝ) : Prop :=
  ∃ O : Square n,
    (∀ i j,eval₂Hom (Int.castRingHom ℝ) (chartEnv w O) (orthogonalChartPolynomial i j)=0) ∧
    ∀ I : Finset (Fin n),I.card=H.card → 0≤physicalScoreEvaluation w O c (physicalScorePolynomial H I)

theorem finite_physical_superlevel_iff {n : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ) (c : ℝ) :
    finitePhysicalSuperlevel H w c ↔ chartPolynomialSuperlevel H w c := by
  unfold finitePhysicalSuperlevel chartPolynomialSuperlevel
  simp only [eval_chart_orthogonal,physical_score_polynomial_iff]

/-- Every lower bound on the actual positive-spectrum minimax is expressed
using one universal positive spectrum and finite integer-polynomial tests. -/
theorem finite_physical_lower_bound {n : ℕ} (H : Finset (Fin n)) (hk : H.card<n) (b : ℝ) :
    b≤VolumePaper.Model.C n H.card ↔ ∀ w : Fin n→ℝ,(∀ i,0<w i) → finitePhysicalSuperlevel H w b := by
  have pos (w : Fin n→ℝ) (h : ∀ i,0<w i) : ∀ i,0<chartSpectrum H w i := by
    intro i
    dsimp only [chartSpectrum]
    split <;> first | exact h i | exact inv_pos.mpr (h i)
  have phys (w : Fin n→ℝ) (h : ∀ i,0<w i) :
      b≤rho (chartSpectrum H w) H.card ↔ finitePhysicalSuperlevel H w b :=
    (chart_superlevel_positive H hk w h b).trans (finite_physical_superlevel_iff H w b).symm
  constructor
  · intro h w hw
    exact (phys w hw).mp (h.trans (universal_C_le_rho hk _ (pos w hw)))
  · intro h
    apply le_csInf (show {z : ℝ | ∃ a : Fin n→ℝ,(∀ i,0<a i) ∧ z=rho a H.card}.Nonempty from
      ⟨_,fun _ => 1,fun _ => one_pos,rfl⟩)
    rintro _ ⟨a,ha,rfl⟩
    have v := (phys _ (pos a ha)).mpr (h _ (pos a ha))
    have eq : chartSpectrum H (chartSpectrum H a)=a := by
      funext i
      by_cases hi : i∈H <;> simp [chartSpectrum,hi]
    rwa [eq] at v

/-- The two strict cuts of each finite physical minimax value. The real
quantifiers have fixed finite dimensions determined entirely by n and k. -/
theorem finite_physical_polynomial_cuts {n k : ℕ} (hk : k<n) (c : ℝ) :
    let H := matchedPositions (Fin.castLEEmb hk.le)
    (VolumePaper.Model.C n k<c ↔ ∃ w : Fin n→ℝ,(∀ i,0<w i) ∧ ¬finitePhysicalSuperlevel H w c) ∧
    (c<VolumePaper.Model.C n k ↔ ∃ b : ℝ,c<b ∧ ∀ w : Fin n→ℝ,(∀ i,0<w i) → finitePhysicalSuperlevel H w b) := by
  let H := matchedPositions (Fin.castLEEmb hk.le)
  have card : H.card=k := by simp [H,matchedPositions]
  have test b : b≤VolumePaper.Model.C n k ↔ ∀ w : Fin n→ℝ,(∀ i,0<w i) → finitePhysicalSuperlevel H w b := by
    simpa only [card] using finite_physical_lower_bound H (by simpa only [card] using hk) b
  constructor
  · rw [←not_le,test]
    push_neg
    rfl
  · constructor
    · intro lt
      obtain ⟨b,hb,bg⟩ := exists_between lt
      exact ⟨b,hb,(test b).mp bg.le⟩
    · rintro ⟨b,hb,bg⟩
      exact hb.trans_le ((test b).mpr bg)

end
end VolumePaper.FixedEnd

