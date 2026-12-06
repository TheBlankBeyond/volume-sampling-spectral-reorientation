import VolumePaper.MultiEndReserve

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- Isolate arbitrary complementary physical axes. Every chosen active
orientation admits an actual a-row omitted principal inverse whose cost
is at most the full original maximin. -/
theorem active_minor_at_game_budget {n k r u a : ℕ} (eqn : n=r+(0+u)) (kn : k≤n)
    (fits : a≤r) (room : a+u≤n-k) (e : Fin r ⊕ Fin (0+u) ≃ Fin n)
    (w : Fin n→ℝ) (wp : ∀j,0<w j) (Q : Square r) (orth : Orthogonal Q) :
    ∃J : Finset (Fin r),J.card=a ∧
      (principal (orientation (fun j => w (e (.inl j))) Q)⁻¹ J)⁻¹.trace≤x w k := by
  classical
  let K := (orientation (fun j => w (e (.inl j))) Q)⁻¹
  have pk : K.PosDef := (orientation_posDef _ (fun _ => wp _) Q orth).inv
  let F (J : Finset (Fin r)) := (principal K J)⁻¹.trace
  let S := {v : ℝ | ∃J : Finset (Fin r),J.card=a ∧ v=F J}
  obtain ⟨J,hJ⟩ := (powersetCard_nonempty.mpr (by simpa using fits) :
    ((univ : Finset (Fin r)).powersetCard a).Nonempty)
  have ne : S.Nonempty := ⟨F J,J,(mem_powersetCard.mp hJ).2,rfl⟩
  have finite : S.Finite := (Set.finite_range F).subset (by rintro v ⟨J,_,rfl⟩; exact ⟨J,rfl⟩)
  obtain ⟨J,jc,attain⟩ := ne.csInf_mem finite
  let b := sInf S
  let d := 1+|b|
  have dp : 0<d := by dsimp only [d]; positivity
  have floor (T : Finset (Fin r)) (large : a≤T.card) : b≤F T := by
    obtain ⟨I,sub,ic⟩ := exists_subset_card_eq large
    have low : b≤F I := csInf_le finite.bddBelow ⟨I,ic,rfl⟩
    let emb : I ↪ T := ⟨fun i => ⟨i.val,sub i.property⟩,fun i j eq => Subtype.ext (congrArg (fun a : T => a.val) eq)⟩
    exact low.trans (inverse_trace_on_subset (principal K T) (pk.submatrix Subtype.val_injective) emb)
  have init := reserve_lifts_active (s:=a) (l:=0) eqn kn (by omega) e w wp d b dp
    (by simp) ⟨Q,orth,fun T card => floor T (by omega)⟩
  have db : b≤d := by dsimp [d]; linarith only [le_abs_self b]
  rw [min_eq_right db] at init
  refine ⟨J,jc,?_⟩
  change F J≤x w k
  rw [←attain]
  exact init

#print axioms active_minor_at_game_budget
end VolumePaper.MultiEnd
