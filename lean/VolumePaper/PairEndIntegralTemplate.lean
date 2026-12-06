import VolumePaper.PairEndFixedCoreWeights
import VolumePaper.PairEndTwoRowLowerCorner
import VolumePaper.UniversalInfimum

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators
noncomputable section

/-- Exact squared pair minor of a normalized matrix with orthogonal
integer columns. The square roots cancel column by column. -/
def integralMinorWeight {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (i j a b : Fin n) : ℚ :=
  ((T i a*T j b-T i b*T j a:ℤ):ℚ)^2 /
    ((columnSquareNorm T a:ℚ)*(columnSquareNorm T b:ℚ))

theorem integral_weight_physical {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (norm : ∀j,0<columnSquareNorm T j) (i j a b : Fin n) :
    let O := normalizedIntegralCore T
    pairWeight (O i) (O j) a b=(integralMinorWeight T i j a b:ℝ) := by
  have pa : 0<(columnSquareNorm T a:ℝ) := by exact_mod_cast norm a
  have pb : 0<(columnSquareNorm T b:ℝ) := by exact_mod_cast norm b
  have sa := Real.sqrt_pos.mpr pa
  have sb := Real.sqrt_pos.mpr pb
  have f :
      (T i a:ℝ)/Real.sqrt (columnSquareNorm T a:ℝ)*
        ((T j b:ℝ)/Real.sqrt (columnSquareNorm T b:ℝ)) -
      (T i b:ℝ)/Real.sqrt (columnSquareNorm T b:ℝ)*
        ((T j a:ℝ)/Real.sqrt (columnSquareNorm T a:ℝ)) =
      ((T i a:ℝ)*T j b-(T i b:ℝ)*T j a)/
        (Real.sqrt (columnSquareNorm T a:ℝ)*Real.sqrt (columnSquareNorm T b:ℝ)) := by
    field_simp [sa.ne',sb.ne'] <;> ring
  dsimp only [pairWeight,normalizedIntegralCore,integralMinorWeight]
  push_cast
  rw [f,div_pow,mul_pow,Real.sq_sqrt pa.le,Real.sq_sqrt pb.le]

def integralTemplateDen {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (l : Fin n→ℚ) (i j : Fin n) : ℚ :=
  ∑a,∑b,l a*l b*integralMinorWeight T i j a b

def integralTemplateNum {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (l : Fin n→ℚ) (i j : Fin n) : ℚ :=
  ∑a,∑b,l a*l b*integralMinorWeight T i j a b*((∑j,l j)-l a-l b)

/-- An actual orthogonal orientation and every pair residual are controlled
by the computed rational lower corner, including corners with zero atoms. -/
theorem integral_template_physical {n : ℕ} (hn : 2≤n)
    (T : Matrix (Fin n) (Fin n) ℤ) (norm : ∀j,0<columnSquareNorm T j)
    (orth : ∀ j k : Fin n,j≠k → ∑i,T i j*T i k=0)
    (l : Fin n→ℚ) (l0 : ∀i,0≤l i) (v : Fin n→ℝ) (vp : ∀i,0<v i)
    (lower : ∀i,(l i:ℝ)≤v i) (c : ℚ)
    (checked : ∀ i j : Fin n,i≠j → 0 < integralTemplateDen T l i j ∧
      c*integralTemplateDen T l i j ≤ integralTemplateNum T l i j) :
    (c:ℝ)≤x v 2 := by
  let O := normalizedIntegralCore T
  have ho := normalized_integral_core T norm orth
  apply x_lower_of_orientation hn v vp O ho
  intro J jc
  obtain ⟨i,j,ij,rfl⟩ := Finset.card_eq_two.mp jc
  let w (a : Fin n) : ℝ := l a
  have sign : 0<(integralTemplateDen T l i j:ℝ) := by exact_mod_cast (checked i j ij).1
  have den : (∑a,∑b,w a*w b*pairWeight (O i) (O j) a b)=(integralTemplateDen T l i j:ℝ) := by
    unfold integralTemplateDen
    push_cast
    simp only [O,integral_weight_physical T norm,w]
  have num : (∑a,∑b,w a*w b*pairWeight (O i) (O j) a b*((∑z,w z)-w a-w b))=
      (integralTemplateNum T l i j:ℝ) := by
    unfold integralTemplateNum
    push_cast
    simp only [O,integral_weight_physical T norm,w]
  have q : (c:ℝ)≤pairQuotient O i j w := by
    unfold pairQuotient
    dsimp only
    rw [num,den]
    exact (le_div_iff₀ sign).mpr (by exact_mod_cast (checked i j ij).2)
  exact q.trans (pair_residual_lower_corner O ho ij w v (fun i=>Rat.cast_nonneg.mpr (l0 i))
    vp lower (den.symm ▸ sign))

#print axioms integral_template_physical
end
end VolumePaper.PairEnd
