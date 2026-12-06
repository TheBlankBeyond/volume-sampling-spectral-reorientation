import VolumePaper.PairEndDirectLarge
import VolumePaper.PairEndDirectEscaping
import VolumePaper.FixedEndDirectOriginal

namespace VolumePaper.PairEnd
open Finset VolumePaper.Model VolumePaper.FixedEnd VolumePaper.PairTail
open scoped BigOperators
noncomputable section

theorem pair_dimension_cast {n m : ℕ} (e : n=m) (v : Fin m→ℝ) (k : ℕ) :
    rho (v ∘ Fin.cast e) k=rho v k := by subst m; rfl

theorem pair_spectral_tail {r : ℕ} (v : Fin (2+(r+1))→ℝ) :
    S₂ v=∑ j : Fin (r+1),v (j.natAdd 2) := by
  rw [direct_tail_sum (Nat.le_add_right _ _),sum_beyond_initial]

theorem pair_small_head_in_order {r : ℕ} (v : Fin (2+(r+1))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v)
    (small : 10*v ((1:Fin 2).castAdd (r+1))≤∑j : Fin (r+1), v (j.natAdd 2)) :
    9/11≤rho v 2 := by
  let e : (r+1)+2=2+(r+1) := by omega
  let w := v ∘ Fin.cast e
  have tail : S₂ w=∑ j : Fin (r+1),v (j.natAdd 2) := by
    have eq : S₂ w=S₂ v := by
      exact (show ∀ {n m : ℕ} (h : n=m) (f : Fin m→ℝ), S₂ (f ∘ Fin.cast h)=S₂ f by
        intro n m h f; subst m; rfl) e v
    exact eq.trans (pair_spectral_tail v)
  have coord : w 1=v ((1:Fin 2).castAdd (r+1)) := by
    apply congrArg v
    apply Fin.ext
    rfl
  have floor := small_second_head (by omega : 0<r+1) w (fun _ => vp _) (fun _ _ h => ord h)
    (by rw [tail,coord]; exact small)
  rwa [pair_dimension_cast e v] at floor

theorem pair_physical_compact_transfer (c K : ℝ) (c1 : c≤1) (csmall : c≤9/11)
    (compact : ∀ {m : ℕ} (v : Fin (2+(m+2))→ℝ), (∀i,0<v i) → Antitone v →
      (∑j : Fin (m+2),v (j.natAdd 2))=1 →
      1/10≤v ((1:Fin 2).castAdd (m+2)) ∧ v ((1:Fin 2).castAdd (m+2))≤K → c≤rho v 2)
    {r : ℕ} (v : Fin (2+(r+1))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (bound : v ((1:Fin 2).castAdd (r+1))≤K*(∑j : Fin (r+1),v (j.natAdd 2))) :
    c≤rho v 2 := by
  by_cases small : 10*v ((1:Fin 2).castAdd (r+1))≤∑j : Fin (r+1),v (j.natAdd 2)
  · exact csmall.trans (pair_small_head_in_order v vp ord small)
  cases r with
  | zero =>
    rw [(dimension_three.2 v vp)]
    exact c1
  | succ m =>
    let S := ∑j : Fin (m+2),v (j.natAdd 2)
    let w i := v i/S
    have sp : 0<S := sum_pos (fun j _ => vp _) univ_nonempty
    have wp i : 0<w i := div_pos (vp i) sp
    have wo : Antitone w := fun i j h => div_le_div_of_nonneg_right (ord h) sp.le
    have one : ∑j : Fin (m+2),w (j.natAdd 2)=1 := by
      change (∑j : Fin (m+2),v (j.natAdd 2)/S)=1
      rw [←sum_div]; exact div_self sp.ne'
    have h1 : 1/10≤w ((1:Fin 2).castAdd (m+2)) := (le_div_iff₀ sp).mpr (by
      have hh := lt_of_not_ge small
      change S<10*v ((1:Fin 2).castAdd (m+2)) at hh
      linarith only [hh])
    have h2 : w ((1:Fin 2).castAdd (m+2))≤K := (div_le_iff₀ sp).mpr bound
    have q : rho w 2=rho v 2 := by
      simpa only [w,div_eq_inv_mul] using physical_rho_scale (by omega : 2≤2+(m+2)) v vp S⁻¹ (inv_pos.mpr sp)
    exact (compact w wp wo one ⟨h1,h2⟩).trans_eq q

theorem pair_physical_large_floor {r : ℕ} (v : Fin (2+(r+1))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v)
    (large : 21*(∑j : Fin (r+1),v (j.natAdd 2))≤v ((1:Fin 2).castAdd (r+1))) :
    7/9<rho v 2 := by
  let S := ∑j : Fin (r+1),v (j.natAdd 2)
  let w i := v i/S
  have sp : 0<S := sum_pos (fun j _ => vp _) univ_nonempty
  have wp i : 0<w i := div_pos (vp i) sp
  have wo : Antitone w := fun i j h => div_le_div_of_nonneg_right (ord h) sp.le
  have one : ∑j : Fin (r+1),w (j.natAdd 2)=1 := by
    change (∑j : Fin (r+1),v (j.natAdd 2)/S)=1
    rw [←sum_div]; exact div_self sp.ne'
  have h : 21≤w ((Fin.last 1).castAdd (r+1)) := (le_div_iff₀ sp).mpr large
  have q : rho w 2=rho v 2 := by
    simpa only [w,div_eq_inv_mul] using physical_rho_scale (by omega : 2≤2+(r+1)) v vp S⁻¹ (inv_pos.mpr sp)
  exact (direct_large_pair_gap w wp wo one h).2.2.trans_eq q

#print axioms pair_physical_compact_transfer
#print axioms pair_physical_large_floor
end
end VolumePaper.PairEnd
