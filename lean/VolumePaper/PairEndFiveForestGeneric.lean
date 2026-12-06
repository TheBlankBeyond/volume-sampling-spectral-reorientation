import VolumePaper.PairEndFiveSpectralSlabs

namespace VolumePaper.PairEnd.FiveSpectral
open VolumePaper.Model

def checkFast {mark : Type} (dec : Box→Bool→mark→Bool)
    (template : Box→ℕ→Bool) (B : Box) : Tree mark→Bool
  | .empty => infeasible (clip B)
  | .template i => template (clip B) i
  | .analytic third m => dec (clip B) third m
  | .binary i l r => checkFast dec template (left (clip B) i) l &&
      checkFast dec template (right (clip B) i) r

def OriginalLower (goal : ℝ) (B : Box) : Prop :=
  ∀ v : Fin 5→ℝ,(∀i,0<v i) → Antitone v → v 2+v 3+v 4=1 → fits B v → goal<rho v 2

theorem binary_assembly (goal : ℝ) (B : Box) (i : Coordinate)
    (l : OriginalLower goal (left (clip B) i)) (r : OriginalLower goal (right (clip B) i)) :
    OriginalLower goal B := by
  intro v vp ord mass fit
  exact (split_covers (clip B) i v (clip_preserves_actual B v ord mass fit)).elim
    (l v vp ord mass) (r v vp ord mass)

theorem checkFast_sound {mark : Type} (dec : Box→Bool→mark→Bool)
    (template : Box→ℕ→Bool) (goal : ℝ)
    (analytic : ∀ B third m,dec B third m=true → OriginalLower goal B)
    (rational : ∀ B i,template B i=true → OriginalLower goal B)
    (T : Tree mark) (B : Box) (pass : checkFast dec template B T=true) :
    OriginalLower goal B := by
  induction T generalizing B with
  | empty =>
    intro v vp ord mass fit
    exact (no_fit pass (clip_preserves_actual B v ord mass fit)).elim
  | template i =>
    intro v vp ord mass fit
    exact rational _ _ pass v vp ord mass (clip_preserves_actual B v ord mass fit)
  | analytic third m =>
    intro v vp ord mass fit
    exact analytic _ third m pass v vp ord mass (clip_preserves_actual B v ord mass fit)
  | binary i l r hl hr =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp pass
    exact binary_assembly goal B i (hl _ a) (hr _ b)

theorem global_assembly {goal : ℝ} (lo : ℤ) (cuts : List ℤ) (hne : cuts≠[])
    (cert : ∀ z∈adjacentSlabs lo cuts,OriginalLower goal (slab z.1 z.2))
    (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : v 2+v 3+v 4=1)
    (lb : (lo:ℝ)≤(S:ℝ)*v 1) (ub : (S:ℝ)*v 1≤(lastCut lo cuts:ℝ)) : goal<rho v 2 := by
  obtain ⟨z,hz,l,u⟩ := cover_adjacent_slabs lo cuts _ lb ub hne
  exact cert z hz v vp ord mass (normalized_fits_slab v vp ord mass ⟨l,u⟩)

#print axioms checkFast_sound
#print axioms global_assembly
end VolumePaper.PairEnd.FiveSpectral
