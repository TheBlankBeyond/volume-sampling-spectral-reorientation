import VolumePaper.FixedEndChart
import VolumePaper.PhysicalRidgeMinors
import VolumePaper.PairTailSpectralData

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Ridge VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

/-- The chart polynomial for one selected minor. The Gram determinant is
the squared selected minor and needs no enumeration of its axis labels. -/
def chartPrincipal {n : ℕ} (H J : Finset (Fin n)) (w : Fin n → ℝ) (O : Square n) : ℝ :=
  let U := Oᵀ.submatrix id (fun j : J => j.val)
  ∑ B ∈ (univ : Finset (Fin n)).powersetCard J.card, chartMonomial H B w*minor (U*Uᵀ) B

/-- Every selected physical determinant is represented on the open chart by
the chart polynomial after multiplying by the product of reciprocal heads. -/
theorem chart_principal_physical {n : ℕ} (H J : Finset (Fin n)) (w : Fin n → ℝ)
    (hw : ∀ j∈H,w j≠0) (O : Square n) :
    chartPrincipal H J w O=(∏ j∈H,w j)*(principal (orientation (chartSpectrum H w) O) J).det := by
  let U := Oᵀ.submatrix id (fun j : J => j.val)
  let a := chartSpectrum H w
  have eq : principal (orientation a O) J=Uᵀ*diagonal a*U := by
    ext i j
    change orientation a O i.val j.val=_
    rw [pairtail_orient_entry,Matrix.mul_apply]
    simp only [U,Matrix.mul_diagonal,transpose_apply,submatrix_apply,id_eq]
  have hgram := minorSum_weighted_gram U a (Fintype.card J)
  rw [minorSum_top] at hgram
  have sets : (univ.filter (fun B : Finset (Fin n) => B.card=Fintype.card J))=
      (univ : Finset (Fin n)).powersetCard J.card := by ext; simp [mem_powersetCard]
  rw [sets] at hgram
  change _=(∏ j∈H,w j)*(principal (orientation a O) J).det
  rw [eq,hgram,mul_sum]
  apply sum_congr rfl
  intro B _
  rw [←mul_assoc]
  congr 1
  rw [←prod_ite_mem_eq H w,←prod_ite_mem_eq B a,←prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases hh : j∈H <;> by_cases hj : j∈B <;> simp [chartMonomial,hh,hj,a,chartSpectrum,hw]

/-- The normalized minor is jointly continuous in every physical orientation
entry and every boundary chart coordinate, including any mixed zero face. -/
theorem chart_principal_continuous {n : ℕ} (H J : Finset (Fin n)) :
    Continuous (fun x : (Fin n → ℝ) × Square n => chartPrincipal H J x.1 x.2) := by
  unfold chartPrincipal
  apply continuous_finsetSum
  intro B _
  apply Continuous.mul
  · unfold chartMonomial
    apply continuous_finsetProd
    intro j _
    by_cases hh : j∈H <;> by_cases hb : j∈B <;> simp [hh,hb] <;> fun_prop
  · unfold minor
    apply Continuous.matrix_det
    apply continuous_matrix
    intro a b
    change Continuous (fun x : (Fin n → ℝ) × Square n => ∑ j : J, x.2 j.val a.val*x.2 j.val b.val)
    fun_prop

/-- Zero-boundary values of every normalized minor are nonnegative. A
strictly positive minor exists exactly when one active nonzero row minor
has strictly positive chart weight. -/
theorem chart_principal_positive {n : ℕ} (H J : Finset (Fin n)) (w : Fin n → ℝ)
    (hw : ∀ i,0≤w i) (O : Square n) :
    let U := Oᵀ.submatrix id (fun j : J => j.val)
    0≤chartPrincipal H J w O ∧
    (0<chartPrincipal H J w O ↔ ∃ B∈(univ : Finset (Fin n)).powersetCard J.card,
      0<chartMonomial H B w ∧ 0<minor (U*Uᵀ) B) := by
  let U := Oᵀ.submatrix id (fun j : J => j.val)
  have hm (B) : 0≤chartMonomial H B w := by
    apply prod_nonneg
    intro j _
    dsimp
    split <;> split <;> first | exact hw _ | norm_num
  have hc (B) : 0≤minor (U*Uᵀ) B := ((Matrix.posSemidef_self_mul_conjTranspose U).submatrix
    (Subtype.val : B → Fin n)).det_nonneg
  have hh (B) : 0≤chartMonomial H B w*minor (U*Uᵀ) B := mul_nonneg (hm B) (hc B)
  refine ⟨sum_nonneg (fun B _ => hh B),?_⟩
  change 0<(∑ B∈(univ : Finset (Fin n)).powersetCard J.card,
      chartMonomial H B w*minor (U*Uᵀ) B)↔_
  rw [sum_pos_iff_of_nonneg (fun B _ => hh B)]
  apply exists_congr
  intro B
  apply and_congr_right
  intro _
  exact ⟨fun h => (mul_pos_iff.mp h).resolve_right (fun neg => neg.1.not_ge (hm B)),
    fun h => mul_pos h.1 h.2⟩

end
end VolumePaper.FixedEnd
