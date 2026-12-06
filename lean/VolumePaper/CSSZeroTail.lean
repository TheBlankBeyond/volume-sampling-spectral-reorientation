import VolumePaper.CSSHeadTail
import VolumePaper.DetFourQuadratics

namespace VolumePaper.CSSEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- The physical head/tail comparison including tail configurations of
zero trace. The latter case is solved by an actual physical row basis. -/
theorem css_head_tail_all {n d q : ℕ} (W : RMat n (d+2)) (Z : RMat n q)
    (hW : Parseval W) (hWZ : Wᵀ*Z=0)
    (A : ℝ) (hA : 0≤A) (hcap : ∀ y,form (Zᵀ*Z) y y≤A*dot y y) :
    ∃ I : Finset (Fin n), I.card=d+2 ∧
      ∃ C : Matrix (Fin n) I ℝ,
        let R := (inclusion I)ᵀ
        C*(R*W)=W ∧
        let M := Z-C*(R*Z)
        (Mᵀ*M).trace≤((d:ℝ)+3)*(Zᵀ*Z).trace-2/3*((Zᵀ*Z).trace-A) := by
  classical
  by_cases hs : 0<(Zᵀ*Z).trace
  · exact css_head_tail W Z hW hWZ A hA hcap hs
  · have tr : (Zᵀ*Z).trace=∑ j : Fin q, ∑ i : Fin n,Z i j^2 := by
      simp [Matrix.trace,Matrix.diag,Matrix.mul_apply,pow_two]
    have zero : Z=0 := by
      ext i j
      rw [Matrix.zero_apply]
      have h := le_of_not_gt hs
      rw [tr] at h
      have ne := sum_nonneg (s:=univ) (fun j' (_ : j'∈univ) =>
        sum_nonneg (s:=univ) (fun i' (_ : i'∈univ) => sq_nonneg (Z i' j')))
      have h₀ := le_antisymm h ne
      have h₁ := (sum_eq_zero_iff_of_nonneg (fun j' _ => sum_nonneg
        (s:=univ) (fun i' (_ : i'∈univ) => sq_nonneg (Z i' j')))).mp h₀ j (mem_univ j)
      have h₂ := (sum_eq_zero_iff_of_nonneg
        (fun i' _ => sq_nonneg (Z i' j))).mp h₁ i (mem_univ i)
      exact (mul_eq_zero.mp (by simpa only [pow_two] using h₂)).elim id id
    obtain ⟨I,hI,hd⟩ := ProjectorLimit.parseval_hasBasis W hW
    let e : Fin (d+2) ≃ I := Fintype.equivOfCardEq (by simpa using hI.symm)
    let M := W.submatrix (Subtype.val ∘ e) id
    let B := (1:Matrix I I ℝ).submatrix e id
    have hM : M.det≠0 := by
      intro hz
      have h := VolumePaper.DetFour.mass_enum W I e
      change (gram W I).det=M.det^2 at h
      exact hd (by rw [h,hz]; norm_num)
    refine ⟨I,hI,W*M⁻¹*B,?_,?_⟩
    · rw [Matrix.mul_assoc,Matrix.mul_assoc,physical_subselector I e W]
      rw [nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM),Matrix.mul_one]
    · simp [zero]
      linarith

#print axioms css_head_tail_all
end VolumePaper.CSSEnd
