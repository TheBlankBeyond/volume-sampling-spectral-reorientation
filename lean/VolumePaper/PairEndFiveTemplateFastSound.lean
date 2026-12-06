import VolumePaper.PairEndFiveTemplateFastSums
import VolumePaper.PairEndFiveTemplateFastCorner
import VolumePaper.PairEndFiveTemplateFastEntries

namespace VolumePaper.PairEnd.FiveTemplateFast
open FiveGroupedAnalytic FiveGroupedAnalytic.Raw

private theorem scaled_test (m n a b T d u : ℚ) (np : 0<n) (bp : 0<b) (Tp : 0<T) (dp : 0<d)
    (h : m*a*T*d≤n*b*u) : 0<2*d/T^2 ∧ m/n*(a/b)*(2*d/T^2)≤2*u/T^3 := by
  constructor
  · positivity
  calc
    _=(2/(n*b*T^3))*(m*a*T*d) := by field_simp
    _≤(2/(n*b*T^3))*(n*b*u) := mul_le_mul_of_nonneg_left h (by positivity)
    _=_ := by field_simp

theorem checkRows_sound (e : Entry) (B : Raw.Box) (m n : ℤ) (ok : checkRows B m n e.rows=true) :
    FiveDeck.accept (FiveSpectral.deckBox (Raw.box B)) ((m:ℚ)/n) (e.deck.map Five.get)=true := by
  obtain ⟨g,rows⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b0,cp,h0,hp,a0,j0,f0,u0,np⟩ := of_decide_eq_true g
  obtain ⟨bp,norm⟩ := normalizer_ratio B cp h0 a0 j0 u0
  have Tp := scale_pos B hp
  have boxG : 0≤(FiveSpectral.deckBox (Raw.box B)).b0 ∧ 0≤(FiveSpectral.deckBox (Raw.box B)).h0 ∧
      0<(FiveSpectral.deckBox (Raw.box B)).h1 ∧ 0≤(FiveSpectral.deckBox (Raw.box B)).a0 ∧
      0≤(FiveSpectral.deckBox (Raw.box B)).j0 ∧ 0≤(FiveSpectral.deckBox (Raw.box B)).f0 := by
    simp only [FiveSpectral.deckBox,Raw.box,FiveSpectral.q,FiveSpectral.S]
    exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity,by positivity⟩
  have lev : FiveDeck.lower (FiveSpectral.deckBox (Raw.box B))=levels (vector B) (size B) :=
    funext (lower_coordinates B hp)
  simp only [FiveDeck.accept,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨boxG,valid_iff e.deck e.nonzero⟩,?_⟩
  intro i j ne
  let w := weightRow (e.deck.map Five.get) i j
  have mem : w∈e.rows := by
    rw [e.weights,weight_rows]
    rcases lt_or_gt_of_ne ne with hi|hj
    · exact ordered_mem _ _ _ hi
    · dsimp only [w];rw [weights_swap_rows];exact ordered_mem _ _ _ hj
  obtain ⟨den,sg⟩ := of_decide_eq_true ((List.all_eq_true.mp rows) w mem)
  rw [score_eq] at sg
  have score := sub_nonneg.mp sg
  rw [lev,denominator_eq,numerator_eq,norm]
  apply scaled_test
  · exact_mod_cast np
  · exact_mod_cast bp
  · exact_mod_cast Tp
  · exact_mod_cast den
  · exact_mod_cast score

end VolumePaper.PairEnd.FiveTemplateFast

