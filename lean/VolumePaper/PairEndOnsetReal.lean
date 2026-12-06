import VolumePaper.PairEndDirectFiniteTargets

namespace VolumePaper.PairEnd.DirectCover.Onset
open Finset VolumePaper.Model
noncomputable section

theorem checked_tree_at_spectrum_padded {m N : ℕ} (hm : 22≤N) (size : m+2≤N)
    (v : Fin (2+(m+2))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (tree : Tree) (B : Box) (ok : check tree B=true) (d : boxDomain B)
    (hx : inside B (spectralPoint v)) :
    7/9+2/(9*(N:ℝ)) < rho v 2 := by
  obtain ⟨_,_,_,_,_,_,_,f⟩ := physical_spectral_point_domain v vp ord mass
  induction tree generalizing B with
  | leaf k =>
    have box := clip_contains hx f
    have ne : k≠.empty := by
      rintro rfl
      obtain hc|hc := of_decide_eq_true (show
        decide ((clip B).a1<(clip B).a0 ∨ (clip B).j1<(clip B).j0)=true from ok)
      · exact (not_lt_of_ge (show (clip B).a0≤(clip B).a1 by exact_mod_cast box.2.2.1.1.trans box.2.2.1.2)) hc
      · exact (not_lt_of_ge (show (clip B).j0≤(clip B).j1 by exact_mod_cast box.2.2.2.1.trans box.2.2.2.2)) hc
    exact finite_leaf_physical_padded hm size v vp ord mass _ k (clip_domain d).1 box ne ok
  | branch ax l r il ir =>
    obtain ⟨ol,orr⟩ := Bool.and_eq_true_iff.mp ok
    have box := clip_contains hx f
    obtain hl|hr := child_contains (clip B) ax (spectralPoint v) box
    · exact il _ ol (child_domain (clip_domain d).1 _ _ box) hl
    · exact ir _ orr (child_domain (clip_domain d).1 _ _ box) hr


theorem checked_tree_at_spectrum {m : ℕ} (hm : 22≤m+2)
    (v : Fin (2+(m+2))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (tree : Tree) (B : Box) (ok : check tree B=true) (d : boxDomain B)
    (hx : inside B (spectralPoint v)) :
    7/9+2/(9*((m+2:ℕ):ℝ)) < rho v 2 :=
  checked_tree_at_spectrum_padded hm le_rfl v vp ord mass tree B ok d hx
end
end VolumePaper.PairEnd.DirectCover.Onset
