import VolumePaper.PairEndFiveGroupedAnalytic
import VolumePaper.PairEndFiveAnalyticTargets

namespace VolumePaper.PairEnd.FiveGroupedAnalytic
open DirectCover VolumePaper.Model
noncomputable section

def accept (B : FiveSpectral.Box) (third angle : Bool) (coeff : ℚ) (k K : ℤ) : Bool :=
  pass B angle k K && FiveSpectral.targetCheck B third coeff K

/-- The actual physical ratio is strictly above any real goal below the
rational comparison coefficient at every accepted Perron or angle box. -/
theorem accept_sound (B : FiveSpectral.Box) (third angle : Bool) (coeff : ℚ) (k K : ℤ)
    (goal : ℝ) (coeffNonneg : 0≤coeff) (strict : goal<(coeff:ℝ))
    (checked : accept B third angle coeff k K=true) (v : Fin 5→ℝ) (vp : ∀i,0<v i)
    (ord : Antitone v) (mass : v 2+v 3+v 4=1) (fit : FiveSpectral.fits B v) : goal<rho v 2 := by
  obtain ⟨passed,target⟩ := Bool.and_eq_true_iff.mp checked
  have lower := pass_sound B angle k K v passed vp ord mass fit
  have chk := passed
  unfold pass groupPass at chk
  simp only [Bool.and_eq_true_iff] at chk
  have dom : boxDomain (directBox B) := by simpa only [domain,boxDomain,decide_eq_true_eq] using chk.1.1.1
  have upper := FiveSpectral.targetCheck_sound B third coeff K coeffNonneg target v vp ord mass dom.2.2.1 fit
  have eq : (FiveSpectral.q K:ℝ)=realUnit K := by simp [FiveSpectral.q,realUnit,FiveSpectral.S,DirectCover.S]
  rw [eq] at upper
  have yp := universal_y_positive (by decide : 2<5) v vp
  exact (lt_div_iff₀ yp).mpr ((mul_lt_mul_of_pos_right strict yp).trans_le (upper.trans lower))

end
end VolumePaper.PairEnd.FiveGroupedAnalytic
