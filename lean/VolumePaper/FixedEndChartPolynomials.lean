import VolumePaper.FixedEndChartMinors
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace VolumePaper.FixedEnd
open Matrix Finset MvPolynomial VolumePaper.Model VolumePaper.Ridge
open scoped BigOperators
noncomputable section

/-- Variables for the normalized spectral chart and every entry of an
explicit real orthogonal orientation. The coefficient ring is exactly ℤ. -/
abbrev ChartVariable (n : ℕ) := Fin n ⊕ (Fin n × Fin n)

def chartEnv {n : ℕ} (w : Fin n→ℝ) (O : Square n) : ChartVariable n→ℝ :=
  Sum.elim w (fun q => O q.1 q.2)

def chartMonomialPolynomial {n : ℕ} (H B : Finset (Fin n)) :
    MvPolynomial (ChartVariable n) ℤ :=
  ∏ i, if i∈H then (if i∈B then 1 else X (.inl i)) else (if i∈B then X (.inl i) else 1)

def chartCoefficientPolynomial {n : ℕ} (H : Finset (Fin n)) (j : ℕ) :
    MvPolynomial (ChartVariable n) ℤ :=
  ∑ B∈(univ : Finset (Fin n)).powersetCard j,chartMonomialPolynomial H B

def chartPrincipalPolynomial {n : ℕ} (H J : Finset (Fin n)) :
    MvPolynomial (ChartVariable n) ℤ :=
  let U : Matrix (Fin n) J (MvPolynomial (ChartVariable n) ℤ) :=
    fun i j => X (.inr (j.val,i))
  ∑ B∈(univ : Finset (Fin n)).powersetCard J.card,
    chartMonomialPolynomial H B*((U*Uᵀ).submatrix (fun i : B => i.val) (fun i : B => i.val)).det

def orthogonalChartPolynomial {n : ℕ} (i j : Fin n) : MvPolynomial (ChartVariable n) ℤ :=
  (∑ t,X (.inr (t,i))*X (.inr (t,j)))-(if i=j then 1 else 0)

private theorem eval_chart_monomial {n : ℕ} (H B : Finset (Fin n))
    (w : Fin n→ℝ) (O : Square n) :
    eval₂Hom (Int.castRingHom ℝ) (chartEnv w O) (chartMonomialPolynomial H B)=chartMonomial H B w := by
  rw [chartMonomialPolynomial,chartMonomial,map_prod]
  apply prod_congr rfl
  intro i _
  by_cases h : i∈H <;> by_cases b : i∈B <;> simp [h,b,chartEnv]

theorem eval_chart_coefficients {n : ℕ} (H : Finset (Fin n)) (j : ℕ)
    (w : Fin n→ℝ) (O : Square n) :
    eval₂Hom (Int.castRingHom ℝ) (chartEnv w O) (chartCoefficientPolynomial H j)=chartCoefficient H w j := by
  simp only [chartCoefficientPolynomial,chartCoefficient,map_sum,eval_chart_monomial]

theorem eval_chart_principal {n : ℕ} (H J : Finset (Fin n)) (w : Fin n→ℝ) (O : Square n) :
    eval₂Hom (Int.castRingHom ℝ) (chartEnv w O) (chartPrincipalPolynomial H J)=chartPrincipal H J w O := by
  let e := eval₂Hom (Int.castRingHom ℝ) (chartEnv w O)
  let U : Matrix (Fin n) J (MvPolynomial (ChartVariable n) ℤ) :=
    fun i j => X (.inr (j.val,i))
  let V := Oᵀ.submatrix id (fun j : J => j.val)
  have ev : U.map e=V := by
    ext i j
    simp [U,V,chartEnv,e,Matrix.map_apply,Matrix.submatrix_apply]
  change e (∑ B∈(univ : Finset (Fin n)).powersetCard J.card,
    chartMonomialPolynomial H B*((U*Uᵀ).submatrix _ _).det)=_
  rw [map_sum,chartPrincipal]
  apply sum_congr rfl
  intro B _
  rw [map_mul,show e (chartMonomialPolynomial H B)=chartMonomial H B w from eval_chart_monomial H B w O]
  rw [e.map_det]
  change chartMonomial H B w*
    ((((U*Uᵀ).submatrix (fun i : B => i.val) (fun i : B => i.val)).map e).det)=
      chartMonomial H B w*minor (V*Vᵀ) B
  rw [←Matrix.submatrix_map,Matrix.map_mul,show Uᵀ.map e=(U.map e)ᵀ from rfl,ev]
  rfl

theorem eval_chart_orthogonal {n : ℕ} (w : Fin n→ℝ) (O : Square n) :
    (∀ i j,eval₂Hom (Int.castRingHom ℝ) (chartEnv w O) (orthogonalChartPolynomial i j)=0) ↔ Orthogonal O := by
  have form (i j : Fin n) :
      eval₂Hom (Int.castRingHom ℝ) (chartEnv w O) (orthogonalChartPolynomial i j)=
        (Oᵀ*O) i j-(1 : Square n) i j := by
    by_cases h : i=j <;> simp [orthogonalChartPolynomial,chartEnv,Matrix.mul_apply,Matrix.one_apply,h]
  constructor
  · intro e
    change Oᵀ*O=1
    ext i j
    exact sub_eq_zero.mp ((form i j).symm.trans (e i j))
  · intro e i j
    rw [form,show Oᵀ*O=1 from e,sub_self]

#print axioms eval_chart_coefficients
#print axioms eval_chart_principal
#print axioms eval_chart_orthogonal

end
end VolumePaper.FixedEnd
