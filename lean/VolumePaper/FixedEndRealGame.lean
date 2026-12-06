import VolumePaper.FixedEndGame
import VolumePaper.DesignRounding

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators Classical
noncomputable section

/-- The finite-law supremum has nonnegative extended-real value. -/
theorem extended_design_nonneg {r k : ℕ} (D : Square r) : 0≤extendedDesign k D := by
  obtain ⟨_,m,p,W,hp,rfl⟩ := designValues_nonempty r
  let cost (f : Fin k → Fin m) : EReal :=
    let X := W.submatrix f id
    let M := D+Xᵀ*X
    if M.PosDef then (M⁻¹.trace : EReal) else ⊤
  have hmin : (0:EReal)≤⨅ f, cost f := by
    apply le_iInf
    intro f
    dsimp only [cost]
    split_ifs with h
    · exact EReal.coe_nonneg.mpr h.inv.posSemidef.trace_nonneg
    · exact le_top
  exact hmin.trans (le_sSup ⟨m,p,W,hp,rfl⟩)

/-- A finite upper bound identifies the complete-lattice definition with the
ordinary real game for every allowed diagonal prior. -/
theorem extended_design_real_of_bound {r k : ℕ} (D : Square r) {C : ℝ}
    (h : extendedDesign k D≤(C:EReal)) :
    ((extendedDesign k D).toReal : EReal)=extendedDesign k D := by
  apply EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top C) h)
  exact ne_bot_of_le_ne_bot (by norm_num : (0:EReal)≠⊥) (extended_design_nonneg D)

end
end VolumePaper.FixedEnd
