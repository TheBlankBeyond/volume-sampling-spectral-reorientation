import VolumePaper.PairEndFiveExactBasicLeaves
import VolumePaper.PairEndFiveRelativePhysical
import VolumePaper.PairEndFiveCoreCertificate
import VolumePaper.PairEndFiveIntegralCoreCheck
import VolumePaper.PairEndFiveRatioIsolant
import VolumePaper.PairEndFiveSpectralDecks
import VolumePaper.PairEndFiveGroupedAnalyticIntegerBridge
import VolumePaper.PairEndFiveGroupedAnalyticTargets

namespace VolumePaper.PairEnd.FiveSpectral
open VolumePaper.Model
open scoped BigOperators
noncomputable section

local instance (B : DirectCover.Box) : Decidable (DirectCover.boxDomain B) := by
  unfold DirectCover.boxDomain
  infer_instance

inductive Mark
  | prefix (K : ℤ)
  | four (K : ℤ)
  | soules (K : ℤ)
  | deleteA (K t : ℤ)
  | deleteR
  | tiltA (K t i : ℤ)
  | tiltR (i : ℤ)
  | core (K : ℤ) (i : ℕ)
  | group (angle : Bool) (k K : ℤ)

def checkedTarget (B : Box) (third : Bool) (K : ℤ) : Bool :=
  FiveGroupedAnalytic.IntegerTarget.check B third 7561552812809 9000000000000 K

theorem checkedTarget_sound (B : Box) (third : Bool) (K : ℤ)
    (h : checkedTarget B third K=true) :
    targetCheck B third fiveRatioIsolant K=true :=
  FiveGroupedAnalytic.IntegerTarget.check_sound B third _ _ _ h

def relativeCorrRat (B : Box) (third : Bool) : ℚ :=
  let c := q B.b.hi
  let L := q B.h.lo*(1+lowerMomentRat B third/c)/(1+c)
  (1+2*L/3)/(1+L)

def relativeGainRat (B : Box) (third : Bool) (i : ℤ) : ℚ :=
  let θ := (i:ℚ)/40
  let H := 1-θ+θ*q B.h.hi
  let a := q B.b.lo
  let c := q B.b.hi
  let U := (momentsRat B third).1
  1+(1-H)*(1-U)*min (a/((a+H)*(a+U))) (c/((c+H)*(c+U)))

def relativeLostRat (B : Box) (i : ℤ) : ℚ :=
  let θ := (i:ℚ)/40
  q B.b.lo/(θ+(1-θ)*q B.h.hi)+max 0 (1-q B.a.hi-q B.j.hi)

def analyticCheck (B : Box) (third : Bool) : Mark→Bool
  | .prefix K => checkedTarget B third K && prefixCheck B K
  | .four K => checkedTarget B third K && fourCheck B K
  | .soules K => checkedTarget B third K &&
      decide (DirectCover.boxDomain (commonBox B) ∧ K≤soulesScore B)
  | .deleteA K t => checkedTarget B third K &&
      decide (DirectCover.boxDomain (commonBox B) ∧ q t≤lowerMomentRat B third ∧
        K≤2*DirectCover.rd (B.b.lo+t) (B.b.lo+S))
  | .deleteR => decide (0≤B.h.lo ∧ 3*fiveRatioIsolant*relativeCorrRat B third≤2)
  | .tiltA K t i => checkedTarget B third K &&
      decide (DirectCover.boxDomain (commonBox B) ∧ q t≤lowerMomentRat B third ∧
        0 ≤ i ∧ i≤40 ∧ K≤min (tiltScores B t i).1 (tiltScores B t i).2)
  | .tiltR i => decide (0≤B.h.lo ∧ 0 ≤ i ∧ i≤40 ∧
      0<q B.b.lo ∧ q B.h.hi≤1 ∧
      fiveRatioIsolant*relativeMeanRat B third≤relativeLostRat B i ∧
      3*fiveRatioIsolant*relativeCorrRat B third≤2*relativeGainRat B third i)
  | .core K i =>
    checkedTarget B third K && integralCoreCheck B (fixedCoreDeck[i]?.getD 0) K
  | .group angle k K =>
    FiveGroupedAnalytic.pass B angle k K && checkedTarget B third K

def validMark (B : Box) (third : Bool) (m : Mark) : Bool :=
  decide (0≤B.h.lo) && analyticCheck B third m

set_option maxHeartbeats 1800000 in
theorem mark_sound (B : Box) (third : Bool) (m : Mark) (cert : validMark B third m=true)
    (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : v 2+v 3+v 4=1) (fit : fits B v) :
    fiveDirectConstant<rho v 2 := by
  obtain ⟨h,checked⟩ := Bool.and_eq_true_iff.mp cert
  have h0 : 0≤B.h.lo := of_decide_eq_true h
  have cpos : (0:ℝ)≤fiveRatioIsolant := by exact_mod_cast five_ratio_isolant_pos.le
  have absolute (K : ℤ) (c : checkedTarget B third K=true) :
      (fiveRatioIsolant:ℝ)*y v 2≤(q K:ℝ) :=
    targetCheck_sound B third _ K five_ratio_isolant_pos.le (checkedTarget_sound B third K c)
      v vp ord mass h0 fit
  have wrap {K : ℤ} (c : checkedTarget B third K=true) (z : (q K:ℝ)≤x v 2) :
      fiveDirectConstant<rho v 2 :=
    analytic_ratio_strict v vp five_ratio_isolant_strict (absolute K c) z
  have finish (z : (fiveRatioIsolant:ℝ)*y v 2≤x v 2) :
      fiveDirectConstant<rho v 2 := by
    have yp : 0<y v 2 := universal_y_positive (by decide) v vp
    exact (lt_div_iff₀ yp).mpr ((mul_lt_mul_of_pos_right five_ratio_isolant_strict yp).trans_le z)
  cases m with
  | «prefix» K =>
      obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp checked
      exact wrap r (prefixCheck_sound B K s v vp ord mass fit)
  | four K =>
      obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp checked
      exact wrap r (fourCheck_sound B K s v vp ord fit)
  | soules K =>
      obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨d,sc⟩ := of_decide_eq_true s
      exact wrap r (soules_closed B K sc v vp ord mass d fit)
  | deleteA K t =>
      obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨d,t0,sc⟩ := of_decide_eq_true s
      have t' : (q t:ℝ)≤(lowerMomentRat B third:ℝ) := by exact_mod_cast t0
      rw [cast_lowerMomentRat] at t'
      exact wrap r (deletion_closed B third K t t' sc v vp ord mass d fit)
  | deleteR =>
      obtain ⟨_,sc⟩ := of_decide_eq_true checked
      apply finish (deletion_relative_closed B third v vp ord mass h0 fit cpos ?_)
      have rr : (3:ℝ)*(fiveRatioIsolant:ℝ)*(relativeCorrRat B third:ℝ)≤2 := by exact_mod_cast sc
      simp only [relativeCorrRat,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_one,
        Rat.cast_ofNat,cast_lowerMomentRat] at rr
      exact rr
  | tiltA K t i =>
      obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨d,t0,i0,i1,sc⟩ := of_decide_eq_true s
      have t' : (q t:ℝ)≤(lowerMomentRat B third:ℝ) := by exact_mod_cast t0
      rw [cast_lowerMomentRat] at t'
      exact wrap r (tilt_absolute_closed B third K t i t' i0 i1 sc v vp ord mass d fit)
  | tiltR i =>
      obtain ⟨_,i0,i1,bp,H1,lost,gain⟩ := of_decide_eq_true checked
      have θ0 : (0:ℝ)≤(i:ℝ)/40 := div_nonneg (by exact_mod_cast i0) (by norm_num)
      have θ1 : (i:ℝ)/40≤1 := (div_le_one (by norm_num : (0:ℝ)<40)).mpr (by exact_mod_cast i1)
      apply finish (tilt_relative_closed B third v vp ord mass h0 fit θ0 θ1 cpos
        (by exact_mod_cast bp) (by exact_mod_cast H1) ?_ ?_)
      · have r : (fiveRatioIsolant:ℝ)*(relativeMeanRat B third:ℝ)≤(relativeLostRat B i:ℝ) := by
          exact_mod_cast lost
        simpa only [cast_relativeMeanRat,relativeLostRat,Rat.cast_add,Rat.cast_div,Rat.cast_mul,
          Rat.cast_sub,Rat.cast_max,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,Rat.cast_intCast] using r
      · have r : (3:ℝ)*(fiveRatioIsolant:ℝ)*(relativeCorrRat B third:ℝ)≤2*(relativeGainRat B third i:ℝ) := by
          exact_mod_cast gain
        simpa only [relativeCorrRat,relativeGainRat,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,
          Rat.cast_min,Rat.cast_one,Rat.cast_ofNat,Rat.cast_intCast,cast_lowerMomentRat,cast_momentsRat_U] using r
  | core K i =>
      obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp checked
      exact wrap r (coreCheck_physical B _ K (integralCoreCheck_sound B _ K s) v vp ord mass fit)
  | group angle k K =>
      obtain ⟨p,t⟩ := Bool.and_eq_true_iff.mp checked
      have g : FiveGroupedAnalytic.accept B third angle fiveRatioIsolant k K=true :=
        Bool.and_eq_true_iff.mpr ⟨p,checkedTarget_sound B third K t⟩
      exact FiveGroupedAnalytic.accept_sound B third angle fiveRatioIsolant k K fiveDirectConstant
        five_ratio_isolant_pos.le five_ratio_isolant_strict g v vp ord mass fit

#print axioms mark_sound

end
end VolumePaper.PairEnd.FiveSpectral
