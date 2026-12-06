import VolumePaper.FixedEndPhysicalUpper
import VolumePaper.PairEndInverse
import Mathlib.Data.EReal.Basic

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design VolumePaper.PairTail
open scoped BigOperators Topology Classical
noncomputable section

/-- The manuscript's regularized design in the complete extended real line.
A singular word has value positive infinity; all support labels are positive-mass. -/
def extendedDesign {r : ℕ} (k : ℕ) (D : Square r) : EReal :=
  sSup {z | ∃ (m : ℕ) (p : Fin m → ℝ) (W : RMat m r), Isotropic p W ∧
    z=⨅ f : Fin k → Fin m, let X := W.submatrix f id
        let M := D+Xᵀ*X
        if M.PosDef then (M⁻¹.trace : EReal) else ⊤}

/-- A strict upper bound on the extended finite-law game provides a nonsingular
design tuple for every finite law, including singular limiting priors. -/
theorem extended_design_word {r k m : ℕ} (D : Square r) (p : Fin m → ℝ)
    (W : RMat m r) (hp : Isotropic p W) (C : ℝ) (hC : extendedDesign k D < (C:EReal)) :
    ∃ f : Fin k → Fin m, let X := W.submatrix f id
      (D+Xᵀ*X).PosDef ∧ (D+Xᵀ*X)⁻¹.trace<C := by
  let cost (f : Fin k → Fin m) : EReal :=
    let X := W.submatrix f id
    let M := D+Xᵀ*X
    if M.PosDef then (M⁻¹.trace : EReal) else ⊤
  have le : (⨅ f, cost f) ≤ extendedDesign k D := le_sSup ⟨m,p,W,hp,rfl⟩
  obtain ⟨f,hf⟩ := iInf_lt_iff.mp (le.trans_lt hC)
  let X := W.submatrix f id
  by_cases h : (D+Xᵀ*X).PosDef
  · exact ⟨f,h,by simpa only [cost,show W.submatrix f id=X from rfl,if_pos h,
      EReal.coe_lt_coe_iff] using hf⟩
  · simp only [cost,show W.submatrix f id=X from rfl,if_neg h,not_top_lt] at hf

/-- Scaling only the observations by the precision factor c⁻¹ inflates the
optimal regularized trace by at most c, even on singular-prior faces. -/
theorem scaled_design_word {r k m : ℕ} (D : Square r) (hd : D.PosSemidef)
    (p : Fin m → ℝ) (W : RMat m r) (hp : Isotropic p W)
    (G c : ℝ) (hG : extendedDesign k D < (G:EReal)) (hc : 1≤c) :
    ∃ f : Fin k → Fin m, let X := W.submatrix f id
      let B := D+c⁻¹ • (Xᵀ*X)
      B.det≠0 ∧ B⁻¹.trace<c*G := by
  obtain ⟨f,hM,hG'⟩ := extended_design_word D p W hp G hG
  let X := W.submatrix f id
  let M := D+Xᵀ*X
  let B := D+c⁻¹ • (Xᵀ*X)
  have cp : 0<c := lt_of_lt_of_le zero_lt_one hc
  have ci : 0<c⁻¹ := inv_pos.mpr cp
  have split : B-c⁻¹ • M=(1-c⁻¹) • D := by
    simp only [B,M,smul_add,sub_smul,one_smul]
    abel
  have hgap : (B-c⁻¹ • M).PosSemidef := by
    rw [split]
    exact hd.smul (sub_nonneg.mpr (inv_le_one_of_one_le₀ hc))
  have hB : B.PosDef := by
    convert (hM.smul ci).add_posSemidef hgap using 1 <;> abel
  have hT := PairEnd.trace_inv_antitone B (c⁻¹ • M) hB (hM.smul ci) hgap
  rw [inv_smul_real M ci.ne' hM.det_pos.ne',inv_inv,trace_smul,smul_eq_mul] at hT
  exact ⟨f,hB.det_pos.ne',hT.trans_lt (mul_lt_mul_of_pos_left hG' cp)⟩

end
end VolumePaper.FixedEnd
