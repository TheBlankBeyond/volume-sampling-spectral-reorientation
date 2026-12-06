import VolumePaper.FixedEndChartJointFit

namespace VolumePaper.FixedEnd
open Matrix Finset Filter Set VolumePaper.Model
open scoped Topology
noncomputable section

def chartCandidateCosts {n k : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ) (O : Square n) : Set ℝ :=
  {c | ∃ (I : Fin k↪Fin n) (D : RMat k n),
    (∀ i∈chartHard H w,∀ j,chartError O I D i j=0) ∧ c=chartLoss H w O I D}

def chartFixedScore {n k : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ) (O : Square n) : ℝ :=
  sInf (chartCandidateCosts (k:=k) H w O)

theorem chart_costs_bddBelow {n k : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ)
    (O : Square n) (hw : ∀ i,0≤w i) : BddBelow (chartCandidateCosts (k:=k) H w O) := by
  refine ⟨0,?_⟩
  rintro _ ⟨I,D,_,rfl⟩
  apply sum_nonneg
  intro i _
  have p : 0≤chartSpectrum H w i := by
    unfold chartSpectrum
    split <;> first | exact hw i | exact inv_nonneg.mpr (hw i)
  exact mul_nonneg p (sum_nonneg (fun j _ => sq_nonneg _))

theorem chart_costs_nonempty {n k : ℕ} (H : Finset (Fin n)) (w : Fin n→ℝ)
    (O : Square n) (hO : Orthogonal O) (Hk : H.card≤k) (kn : k≤n) :
    (chartCandidateCosts (k:=k) H w O).Nonempty := by
  let T := chartHard H w
  have th : T.card≤H.card := card_le_card (filter_subset _ _)
  obtain ⟨I,hI,D,hD⟩ := chart_basis_fits_hard T (th.trans Hk) kn O hO
  let α : Fin k≃I := (Fintype.equivFinOfCardEq ((Fintype.card_coe I).trans hI)).symm
  let f : Fin k↪Fin n := α.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let W : RMat k n := D.submatrix α id
  refine ⟨chartLoss H w O f W, f,W,?_,rfl⟩
  intro i hi j
  let V : Matrix T I ℝ := Oᵀ.submatrix Subtype.val Subtype.val
  have e : V.submatrix id α * W = V*D := submatrix_mul_equiv V D (Equiv.refl T) α (Equiv.refl (Fin n))
  have ee := congrArg (fun M : Matrix T (Fin n) ℝ => M ⟨i,hi⟩ j) (e.trans hD)
  change ((Oᵀ.submatrix id f)*W) i j=Oᵀ i j at ee
  change Oᵀ i j-((Oᵀ.submatrix id f)*W) i j=0
  rw [ee,sub_self]

/-- The singular-face constrained payoff is jointly upper
semicontinuous on the closed spectrum chart and the real orthogonal
orientation space. This statement needs no minimizer in the coefficient
variables. -/
theorem chart_fixed_score_upper_semicontinuous {n k : ℕ} (H : Finset (Fin n)) (p : Fin n)
    (Hk : H.card≤k) (kn : k≤n) :
    UpperSemicontinuous (fun z : closedChart H p × {O : Square n | Orthogonal O} =>
      chartFixedScore (k:=k) H z.1.val z.2.val) := by
  intro z b hb
  let w := z.1.val
  let O := z.2.val
  obtain ⟨_,⟨I,D,hd,rfl⟩,low⟩ := exists_lt_of_csInf_lt
    (chart_costs_nonempty H w O z.2.property Hk kn) hb
  let P (q : closedChart H p × {O : Square n | Orthogonal O}) : (Fin n→ℝ)×Square n :=
    (q.1.val,q.2.val)
  have pc : Continuous P := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have e := pc.continuousAt.eventually (chart_strict_fit_near H w O z.2.property I D hd b low)
  filter_upwards [e] with q hq
  obtain ⟨A,hA,lo⟩ := hq
  have bp : BddBelow (chartCandidateCosts (k:=k) H q.1.val q.2.val) :=
    chart_costs_bddBelow H q.1.val q.2.val (fun i => q.1.property.1.1 i)
  exact (csInf_le bp ⟨I,A,hA,rfl⟩ : chartFixedScore H q.1.val q.2.val≤_).trans_lt lo

#print axioms chart_costs_nonempty
#print axioms chart_fixed_score_upper_semicontinuous

end
end VolumePaper.FixedEnd
