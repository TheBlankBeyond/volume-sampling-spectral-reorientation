import VolumePaper.FixedEndChartPhysicalPredicate
import VolumePaper.FixedEndChartTopology
import Mathlib.Topology.Maps.Proper.Basic

namespace VolumePaper.FixedEnd
open Set Filter Finset Matrix VolumePaper.Model
open scoped Topology
noncomputable section

def chartPolynomialSuperlevel {n : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ) (b : ℝ) : Prop :=
  ∃ O : Square n,Orthogonal O ∧ ∀ I : Finset (Fin n),I.card=H.card →
    b*((H.card:ℝ)+1)*chartCoefficient H w (H.card+1)*chartPrincipal H I w O≤
      chartCoefficient H w H.card*chartExtensionSum H I w O

/-- The polynomial superlevel predicate has a closed graph after the
orthogonal max, including points on singular chart faces. -/
theorem chart_superlevel_closed_graph {n : ℕ} (H : Finset (Fin n)) :
    IsClosed {t : (Fin n→ℝ) × ℝ | chartPolynomialSuperlevel H t.1 t.2} := by
  let Ω := {O : Square n | Orthogonal O}
  letI : CompactSpace Ω := isCompact_iff_compactSpace.mp (ProjectorLimit.compact_parseval n n)
  let D := {x : ((Fin n→ℝ) × ℝ)×Ω | ∀ I : Finset (Fin n),I.card=H.card →
    x.1.2*((H.card:ℝ)+1)*chartCoefficient H x.1.1 (H.card+1)*chartPrincipal H I x.1.1 x.2.val≤
      chartCoefficient H x.1.1 H.card*chartExtensionSum H I x.1.1 x.2.val}
  have h₁ : Continuous (fun x : ((Fin n→ℝ) × ℝ)×Ω => x.1.1) := continuous_fst.fst
  have h₂ : Continuous (fun x : ((Fin n→ℝ) × ℝ)×Ω => x.1.2) := continuous_fst.snd
  have h₃ : Continuous (fun x : ((Fin n→ℝ) × ℝ)×Ω => x.2.val) := continuous_subtype_val.comp continuous_snd
  have cp (I : Finset (Fin n)) :
      Continuous (fun x : ((Fin n→ℝ) × ℝ)×Ω => chartPrincipal H I x.1.1 x.2.val) :=
    (chart_principal_continuous H I).comp (h₁.prodMk h₃)
  have cs (I : Finset (Fin n)) :
      Continuous (fun x : ((Fin n→ℝ) × ℝ)×Ω => chartExtensionSum H I x.1.1 x.2.val) :=
    continuous_finsetSum _ (fun j _ => cp (insert j I))
  have hd : IsClosed D := by
    unfold D
    simp only [setOf_forall]
    exact isClosed_iInter (fun I => isClosed_iInter (fun _ => isClosed_le
      (((h₂.mul continuous_const).mul ((chart_coefficient_continuous H _).comp h₁)).mul (cp I))
      (((chart_coefficient_continuous H _).comp h₁).mul (cs I))))
  have dis : Prod.fst '' D={t : (Fin n→ℝ) × ℝ | chartPolynomialSuperlevel H t.1 t.2} := by
    ext t
    constructor
    · rintro ⟨⟨_,O⟩,h,rfl⟩
      exact ⟨O.val,O.property,h⟩
    · rintro ⟨O,hO,h⟩
      exact ⟨(t,⟨O,hO⟩),h,rfl⟩
  rw [←dis]
  exact isClosedMap_fst_of_compactSpace _ hd

theorem chart_polynomial_upper_semicontinuous {n : ℕ} (H : Finset (Fin n)) (p : Fin n)
    (F : (Fin n→ℝ)→ℝ)
    (meaning : ∀ w∈closedChart H p,∀ b, b≤F w ↔ chartPolynomialSuperlevel H w b) :
    UpperSemicontinuousOn F (closedChart H p) := by
  rw [←upperSemicontinuousOn_iff_restrict]
  apply upperSemicontinuous_iff_isClosed_preimage.mpr
  intro b
  have h := (chart_superlevel_closed_graph H).preimage
    (continuous_subtype_val.prodMk continuous_const : Continuous
      (fun g : closedChart H p => (g.val,b)))
  convert h using 1
  ext w
  exact meaning w.val w.property b

#print axioms chart_superlevel_closed_graph
#print axioms chart_polynomial_upper_semicontinuous
end
end VolumePaper.FixedEnd
