import VolumePaper.PairEndDirectRigidity
import VolumePaper.PairEndDirectEscaping

namespace VolumePaper.PairEnd
open Finset Filter VolumePaper.Model VolumePaper.PairTail VolumePaper.FixedEnd
open scoped Topology
noncomputable section

/-- Compose the verified endpoint limits and the compact separation. The
finite compact gap need only hold on the original positive spectra with
bounded second head. The exact finite-dimensional rounded bracket is
independent of this limit argument. -/
theorem direct_global_rigidity_from_compact
    (compact : ∀ {m : ℕ} (v : Fin (2+(m+1))→ℝ), (∀ i,0<v i) → Antitone v →
      v ((Fin.last 1).castAdd (m+1))≤54*S₂ v → 7/9+3/2000≤rho v 2)
    {m : ℕ→ℕ} (v : ∀j,Fin (2+(m j+1))→ℝ) (vp : ∀ j i,0<v j i)
    (ord : ∀ j,Antitone (v j)) (grow : Tendsto (fun j => (m j:ℝ)+1) atTop atTop) :
    let M := fun j => (m j:ℝ)+1
    let A := fun j => v j ((0:Fin (m j+1)).natAdd 2)/S₂ (v j)
    let H := fun j => S₂ (v j)/v j ((Fin.last 1).castAdd (m j+1))
    (Tendsto (fun j => rho (v j) 2) atTop (𝓝 (7/9)) ↔
      Tendsto A atTop (𝓝 0) ∧ Tendsto H atTop (𝓝 0)) ∧
    (Tendsto (fun j => M j*(rho (v j) 2-(7/9+2/(9*M j)))) atTop (𝓝 0) ↔
      Tendsto (fun j => M j*A j) atTop (𝓝 1) ∧ Tendsto (fun j => M j*H j) atTop (𝓝 0)) := by
  let M := fun j => (m j:ℝ)+1
  let A := fun j => v j ((0:Fin (m j+1)).natAdd 2)/S₂ (v j)
  let H := fun j => S₂ (v j)/v j ((Fin.last 1).castAdd (m j+1))
  let R := fun j => rho (v j) 2
  let E := fun j => M j*(R j-(7/9+2/(9*M j)))
  have Mp j : 0<M j := by dsimp [M]; positivity
  have large (L : Tendsto R atTop (𝓝 (7/9))) :
        ∀ᶠ j in atTop,54*S₂ (v j)≤v j ((Fin.last 1).castAdd (m j+1)) := by
    filter_upwards [L.eventually_lt_const (show (7/9:ℝ)<7/9+3/2000 by norm_num)] with j hj
    by_contra! n
    exact (not_lt_of_ge (compact (v j) (vp j) (ord j) n.le)) hj
  change (Tendsto R atTop (𝓝 (7/9)) ↔ Tendsto A atTop (𝓝 0) ∧ Tendsto H atTop (𝓝 0)) ∧
    (Tendsto E atTop (𝓝 0) ↔ Tendsto (fun j => M j*A j) atTop (𝓝 1) ∧
      Tendsto (fun j => M j*H j) atTop (𝓝 0))
  constructor
  · constructor
    · intro h
      exact (direct_large_rigidity v vp ord (large h)).1 h
    · rintro ⟨ha,hh⟩
      have nn j : 3≤2+(m j+1) := by omega
      exact (direct_first_sufficiency nn v vp ord ha hh).2.2
  · constructor
    · intro h
      have divE : Tendsto (fun j => (E j+2/9)/M j) atTop (𝓝 0) :=
        (h.add_const (2/9:ℝ)).div_atTop grow
      have rr : Tendsto R atTop (𝓝 (7/9)) := by
        have q := divE.add_const (7/9:ℝ)
        rw [zero_add] at q
        exact q.congr (fun j => by
          change (M j*(R j-(7/9+2/(9*M j)))+2/9)/M j+7/9=R j
          field_simp [(Mp j).ne']
          ring)
      exact (direct_large_rigidity v vp ord (large rr)).2 grow h
    · rintro ⟨ha,hh⟩
      exact direct_second_sufficiency v vp ord grow ha hh

#print axioms direct_global_rigidity_from_compact

theorem positive_head_reciprocal_limit {h : ℕ→ℝ} (hp : ∀j,0<h j) :
    Tendsto h atTop (𝓝 0) ↔ Tendsto (fun j => (h j)⁻¹) atTop atTop := by
  constructor
  · intro ht
    apply tendsto_atTop.2
    intro B
    let L := max B 1
    have Lp : 0<L := zero_lt_one.trans_le (le_max_right _ _)
    filter_upwards [ht.eventually_lt_const (one_div_pos.mpr Lp)] with j hj
    have C : L<1/h j := (lt_div_iff₀ (hp j)).mpr (by
      have w := (lt_div_iff₀ Lp).mp hj
      simpa only [mul_comm] using w)
    exact (le_max_left B 1).trans (by simpa only [one_div] using C.le)
  · intro ht
    apply ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop ht).congr
    intro j
    simp only [one_div,inv_inv]

/-- The two global equivalences expressed in the manuscript coordinates:
the direct second head tends to infinity, on the original scale or after
division by the true tail count, and the largest tail has the stated limit. -/
theorem direct_global_rigidity_physical_from_compact
    (compact : ∀ {m : ℕ} (v : Fin (2+(m+1))→ℝ), (∀ i,0<v i) → Antitone v →
      v ((Fin.last 1).castAdd (m+1))≤54*S₂ v → 7/9+3/2000≤rho v 2)
    {m : ℕ→ℕ} (v : ∀j,Fin (2+(m j+1))→ℝ) (vp : ∀ j i,0<v j i)
    (ord : ∀ j,Antitone (v j)) (grow : Tendsto (fun j => (m j:ℝ)+1) atTop atTop) :
    let M := fun j => (m j:ℝ)+1
    let A := fun j => v j ((0:Fin (m j+1)).natAdd 2)/S₂ (v j)
    let b := fun j => v j ((Fin.last 1).castAdd (m j+1))/S₂ (v j)
    (Tendsto (fun j => rho (v j) 2) atTop (𝓝 (7/9)) ↔
      Tendsto b atTop atTop ∧ Tendsto A atTop (𝓝 0)) ∧
    (Tendsto (fun j => M j*(rho (v j) 2-(7/9+2/(9*M j)))) atTop (𝓝 0) ↔
      Tendsto (fun j => b j/M j) atTop atTop ∧ Tendsto (fun j => M j*A j) atTop (𝓝 1)) := by
  let M := fun j => (m j:ℝ)+1
  let H := fun j => S₂ (v j)/v j ((Fin.last 1).castAdd (m j+1))
  let b := fun j => v j ((Fin.last 1).castAdd (m j+1))/S₂ (v j)
  have Spos j : 0<S₂ (v j) := by
    rw [direct_tail_sum (Nat.le_add_right _ _),sum_beyond_initial]
    exact sum_pos (fun i _ => vp j _) univ_nonempty
  have Hp j : 0<H j := div_pos (Spos j) (vp j _)
  have Mp j : 0<M j := by dsimp [M]; positivity
  have e1 : Tendsto H atTop (𝓝 0) ↔ Tendsto b atTop atTop := by
    simpa only [H,b,inv_div] using positive_head_reciprocal_limit Hp
  have e2 : Tendsto (fun j => M j*H j) atTop (𝓝 0) ↔ Tendsto (fun j => b j/M j) atTop atTop := by
    simpa only [H,b,mul_inv,inv_div,inv_inv,div_eq_mul_inv,mul_comm] using
      positive_head_reciprocal_limit (fun j => mul_pos (Mp j) (Hp j))
  have both := direct_global_rigidity_from_compact compact v vp ord grow
  change ((Tendsto (fun j => rho (v j) 2) atTop (𝓝 (7/9)) ↔ _) ∧
     (Tendsto (fun j => M j*(rho (v j) 2-(7/9+2/(9*M j)))) atTop (𝓝 0) ↔ _))
  exact ⟨both.1.trans (and_comm.trans (and_congr e1 Iff.rfl)),
    both.2.trans (and_comm.trans (and_congr e2 Iff.rfl))⟩

#print axioms direct_global_rigidity_physical_from_compact
end
end VolumePaper.PairEnd
