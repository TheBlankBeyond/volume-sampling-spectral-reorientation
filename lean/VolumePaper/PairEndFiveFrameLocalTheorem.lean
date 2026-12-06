import VolumePaper.PairEndFiveFrameFace0Neg
import VolumePaper.PairEndFiveFrameFace0Pos
import VolumePaper.PairEndFiveFrameFace1Neg
import VolumePaper.PairEndFiveFrameFace1Pos
import VolumePaper.PairEndFiveFrameFace2Neg
import VolumePaper.PairEndFiveFrameFace2Pos
import VolumePaper.PairEndFiveFrameFace3Neg
import VolumePaper.PairEndFiveFrameFace3Pos
import VolumePaper.PairEndFiveFrameFace4Neg
import VolumePaper.PairEndFiveFrameFace4Pos
import VolumePaper.PairEndFiveFrameFace5Neg
import VolumePaper.PairEndFiveFrameFace5Pos
import VolumePaper.PairEndFiveFrameNormalizeLocal
import VolumePaper.PairEndFiveFrameLocalEquiv

namespace VolumePaper.PairEnd.FiveFrameLocal
open Finset
open scoped BigOperators Classical
noncomputable section

theorem all_faces_strict : FacesStrict := by
  intro j s h y unit tp eq
  rcases h with rfl|rfl
  · fin_cases j
    · exact improving0Pos y unit tp eq
    · exact improving1Pos y unit tp eq
    · exact improving2Pos y unit tp eq
    · exact improving3Pos y unit tp eq
    · exact improving4Pos y unit tp eq
    · exact improving5Pos y unit tp eq
  · fin_cases j
    · exact improving0Neg y unit tp eq
    · exact improving1Neg y unit tp eq
    · exact improving2Neg y unit tp eq
    · exact improving3Neg y unit tp eq
    · exact improving4Neg y unit tp eq
    · exact improving5Neg y unit tp eq

theorem canonical_local_strict {a : ℝ} (ap : 0<a) (eq : 2*a^4+a^2=2)
    (x : Fin 6→ℝ) (near : ∀i,|x i-center a i|≤1/200) (ne : x≠center a) :
    ∃e,0<merit a x e := canonical_strict_of_faces all_faces_strict ap eq x near ne

theorem canonical_local {a : ℝ} (ap : 0<a) (eq : 2*a^4+a^2=2)
    (x : Fin 6→ℝ) (near : ∀i,|x i-center a i|≤1/200) :
    ∃e,0<w x e ∧ (2-a^2)/8*denominator x e≤w x e :=
  canonical_weak_of_faces all_faces_strict ap eq x near

theorem denominator_image (j : Fin 3) (swap common axis : Bool) (x : Fin 6→ℝ) (e : Fin 10) :
    denominator (canonicalize j swap common axis x) e=denominator x (edgeImage j swap e) := by
  let P : Fin 10≃Fin 10 := ⟨edgeImage j swap,edgeImage j swap,
    edge_image_involutive j swap,edge_image_involutive j swap⟩
  unfold denominator
  simp_rw [canonical_weight_image]
  congr 1
  rw [←P.sum_comp (fun f => if adjacent (edgeImage j swap e) f then w x f else 0)]
  apply sum_congr rfl
  intro k _
  change (if adjacent e k then w x (edgeImage j swap k) else 0)=
    (if adjacent (edgeImage j swap e) (edgeImage j swap k) then w x (edgeImage j swap k) else 0)
  rw [adjacent_image]

/-- Every point in any of the chart's marked neighborhoods has a positive
minor and the original, unrounded five-row ratio witness. -/
theorem local_chart_certificate {a : ℝ} (ap : 0<a) (eq : 2*a^4+a^2=2) (x : Fin 6→ℝ)
    (near : ∃ j : Fin 3,∃ swap common axis : Bool,∀i,|x i-template a j swap common axis i|≤1/200) :
    ∃e,0<w x e ∧ (2-a^2)/8*denominator x e≤w x e := by
  obtain ⟨j,swap,common,axis,H⟩ := near
  obtain ⟨e,p,good⟩ := canonical_local ap eq (canonicalize j swap common axis x)
    (canonicalize_near a j swap common axis x H)
  rw [canonical_weight_image] at p good
  rw [denominator_image] at good
  exact ⟨edgeImage j swap e,p,good⟩
end
end VolumePaper.PairEnd.FiveFrameLocal
