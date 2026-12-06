import VolumePaper.PairEndFiveTemplateFastRaw
import VolumePaper.PairEndFiveGroupedAnalyticIntegerBridge
import VolumePaper.PairEndFiveGroupedAnalyticRawBridge

namespace VolumePaper.PairEnd.FiveTemplateFast
open FiveGroupedAnalytic FiveGroupedAnalytic.Raw

theorem scale_pos (B : Raw.Box) (h : 0<B.h.hi) : 0<size B := mul_pos (by decide : 0<S) h

theorem lower_coordinates (B : Raw.Box) (h : 0<B.h.hi) (i : Fin 5) :
    FiveDeck.lower (FiveSpectral.deckBox (Raw.box B)) i=((vector B).get i:ℚ)/size B := by
  have hp : (0:ℚ)<B.h.hi := by exact_mod_cast h
  fin_cases i <;>
    simp [FiveDeck.lower,FiveSpectral.deckBox,Raw.box,FiveSpectral.q,FiveSpectral.S,vector,size,S,Five.get] <;>
    field_simp

theorem normalizer_ratio (B : Raw.Box) (cP : 0<B.b.hi) (hZ : 0≤B.h.lo) (aZ : 0≤B.a.lo)
    (jZ : 0≤B.j.lo) (uZ : 0≤IntegerTarget.U B false) :
    0<normalD B ∧ FiveDeck.normalizer (FiveSpectral.deckBox (Raw.box B))=(normalN B:ℚ)/normalD B := by
  let c := 6*B.b.hi
  let h := 6*B.h.lo
  let u := IntegerTarget.U B false
  let v := IntegerTarget.V B false
  let d := IntegerTarget.D
  have d0 : (0:ℤ)<d := by norm_num [d,IntegerTarget.D,S]
  have cp : (0:ℤ)<c := by dsimp [c];positivity
  have hp : (0:ℤ)≤h := by dsimp [h];positivity
  have uz : (0:ℤ)≤u := uZ
  have QP : (0:ℚ)<c := by exact_mod_cast cp
  have QH : (0:ℚ)≤h := by exact_mod_cast hp
  have QU : (0:ℚ)≤u := by exact_mod_cast uz
  have QD : (0:ℚ)<d := by exact_mod_cast d0
  have aq : (0:ℚ)≤q B.a.lo := by unfold q S;positivity
  have jq : (0:ℚ)≤q B.j.lo := by unfold q S;positivity
  have eq : FiveDeck.normalizer (FiveSpectral.deckBox (Raw.box B))=absoluteMeanRat B false := by
    simp only [FiveDeck.normalizer,FiveSpectral.deckBox,Raw.box,absoluteMeanRat,momentsRat,
      Bool.false_eq_true,if_false]
    change _ = 3*(_/_)
    change _ = 3*((q B.b.hi*(q B.b.hi+_)+q B.h.lo*(q B.b.hi*_+_))/(q B.b.hi*(q B.b.hi+1)+q B.h.lo*(q B.b.hi+_)))
    rw [max_eq_left aq,max_eq_left jq]
    exact mul_div_assoc _ _ _
  have cq : q B.b.hi=(c:ℚ)/d := by simp [q,c,d,IntegerTarget.D,S];ring
  have hq : q B.h.lo=(h:ℚ)/d := by simp [q,h,d,IntegerTarget.D,S];ring
  constructor
  · change 0<d*(c*(c+d)*d+h*(c*d+u));positivity
  · rw [eq]
    unfold absoluteMeanRat
    rw [IntegerTarget.moments_cast,cq,hq]
    dsimp only
    push_cast [normalN,normalD]
    simpa only [c,h,Int.cast_mul,Int.cast_ofNat] using IntegerTarget.absolute_ratio c h u v d QP QH QU QD

end VolumePaper.PairEnd.FiveTemplateFast


