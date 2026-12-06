import VolumePaper.MultiEndPiledTheorem
import VolumePaper.MultiEndTheorem
import VolumePaper.DesignRounding

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators

private theorem frame_supremum_le {h t : ℕ} (ht : t≤h) (A : ℝ)
    (all : ∀U : RMat h t,Parseval U → basisCost U≤A) : B h t≤A := by
  apply csSup_le
  · obtain ⟨U,hU⟩ := VolumePaper.ProjectorLimit.exists_parseval ht
    exact ⟨_,U,hU,rfl⟩
  · rintro _ ⟨U,hU,rfl⟩
    exact all U hU

/-- Finite direct branch of the multilevel converse. The original physical
maximin budget forces the bound for the worst Parseval frame. -/
theorem direct_converse_frame {k m h t g l : ℕ} (hgl : l<g) (ht : 0<t)
    (hth : t≤h) (rk : t*g+l≤k) (v : Fin (k+m) → ℝ) (hv : ∀i,0<v i)
    (hs : Antitone v) (comp : Finset (Fin m)) (nc : comp.card=h*g-t*g)
    (pile : Fin (h*g) → Finset (Fin m))
    (apart : ∀i j,i≠j → Disjoint (pile i) (pile j)) (free : ∀i,Disjoint comp (pile i))
    {η H : ℝ} (hη : 0<η) (mass : ∀i,η≤∑a∈pile i,v (a.natAdd k)) (budget : x v k≤H) :
    let r := t*g
    let L := v ⟨r-1,by have := Nat.mul_pos ht (by omega : 0<g); dsimp only [r]; omega⟩
    let V := ∑j : Fin (k-r-l),(v ⟨r+j.val,by have := j.isLt; omega⟩)⁻¹
    H<L → (k-r-l=0 ∨ H<(k-r-l:ℕ)/V) →
    B h t ≤ H / (η*((g-l:ℕ)-H/L)) := by
  classical
  let r := t*g
  have rp := Nat.mul_pos ht (by omega : 0<g)
  let L := v ⟨r-1,by dsimp [r]; omega⟩
  let V := ∑j : Fin (k-r-l),(v ⟨r+j.val,by have := j.isLt; dsimp [r] at *; omega⟩)⁻¹
  let T := ∑j : Fin m,if k≤j.val then v (j.natAdd k) else 0
  have nT : 0≤T := sum_nonneg (fun j _ => by split_ifs <;> first | exact (hv _).le | exact le_rfl)
  dsimp only
  intro hL hres
  change H<L at hL
  change k-r-l=0 ∨ H<(k-r-l:ℕ)/V at hres
  apply frame_supremum_le hth
  intro U hU
  let b := basisCost U
  let a := ((g-l:ℕ):ℝ)
  have ba := VolumePaper.Ridge.basisCost_nonneg U
  have lp : 0<L := hv _
  have score := (direct_comparison_piles hgl ht hth rk v hv hs comp nc pile apart free hη mass U hU).trans budget
  let z := a*(η*b/(1+η*b/L))
  change T+(if k-r-l=0 then min L z else min ((k-r-l:ℕ)/V) (min L z))≤H at score
  have low : min L z≤H := by
    split_ifs at score with empty
    · linarith
    · have exceed := hres.resolve_left empty
      rcases min_le_iff.mp (show min ((k-r-l:ℕ)/V) (min L z)≤H by linarith) with bad|ok
      · exact False.elim (not_le_of_gt exceed bad)
      · exact ok
  have zlow := (min_le_iff.mp low).resolve_left (not_le_of_gt hL)
  have ratio : H/L<1 := (div_lt_one lp).mpr hL
  have ap : (1:ℝ)≤a := by dsimp only [a]; exact_mod_cast (show 1≤g-l by omega)
  have gap : 0<a-H/L := by linarith
  change b ≤ H/(η*(a-H/L))
  apply (le_div_iff₀ (mul_pos hη gap)).mpr
  have denom : 0<1+η*b/L := by dsimp [b]; positivity
  change a*(η*b/(1+η*b/L)) ≤ H at zlow
  rw [←mul_div_assoc] at zlow
  have core := (div_le_iff₀ denom).mp zlow
  calc
    b*(η*(a-H/L)) = a*(η*b) - H*(η*b/L) := by ring
    _ ≤ H := by linarith only [core]

/-- The finite inverse branch transfers a physical budget to a worst-frame
bound with the exact coefficient and population normalizations of M1. -/
theorem inverse_converse_frame {k m r l g h t : ℕ}
    (hr : 1≤r) (hrk : r+l≤k) (hgl : l<g) (ht : 1≤t) (hth : t≤h)
    (hs : t*g≤m) (hN : h*g≤t*g+r)
    (v : Fin (k+m) → ℝ) (hv : ∀i,0<v i) (horder : Antitone v)
    {H : ℝ} (budget : x v k≤H) :
    let s := t*g
    let N := h*g
    let K := s+r
    let a : ℝ := (N:ℝ)*(K/N:ℕ)
    let D : ℝ := (N:ℝ)*((K+N-1)/N:ℕ)/v ⟨r-1,by omega⟩
    let w := (v ⟨k+s-1,by dsimp only [s]; omega⟩)⁻¹
    let V := ∑i : Fin (k-r-l),(v ⟨r+i.val,by have := i.isLt; omega⟩)⁻¹
    H<a/D → (k-r-l=0 ∨ H<(k-r-l:ℕ)/V) → 0<a*(g-l:ℕ)-H*D →
      B h t ≤ H*(N:ℝ)*w/(a*(g-l:ℕ)-H*D) := by
  classical
  let s := t*g
  let N := h*g
  let K := s+r
  let a : ℝ := (N:ℝ)*(K/N:ℕ)
  let D : ℝ := (N:ℝ)*((K+N-1)/N:ℕ)/v ⟨r-1,by omega⟩
  let w := (v ⟨k+s-1,by dsimp only [s]; omega⟩)⁻¹
  let V := ∑i : Fin (k-r-l),(v ⟨r+i.val,by have := i.isLt; omega⟩)⁻¹
  dsimp only
  intro hhead hres gap
  change H<a/D at hhead
  change k-r-l=0 ∨ H<(k-r-l:ℕ)/V at hres
  change 0<a*(g-l:ℕ)-H*D at gap
  have np : 0<N := Nat.mul_pos (by omega) (by omega)
  have np' : (0:ℝ)<N := by exact_mod_cast np
  have hD : 0≤D := div_nonneg (mul_nonneg np'.le (Nat.cast_nonneg _)) (hv _).le
  have hw : 0<w := inv_pos.mpr (hv _)
  apply frame_supremum_le hth
  intro U hU
  let b := basisCost U
  let z := a*(g-l:ℕ)*b/((N:ℝ)*w+D*b)
  have low := (inverse_comparison hr hrk hgl ht hth hs hN v hv horder U hU).trans budget
  change (if k-r-l=0 then min (a/D) z else min ((k-r-l:ℕ)/V) (min (a/D) z))≤H at low
  have sm : min (a/D) z≤H := by
    split_ifs at low with empty
    · exact low
    · exact (min_le_iff.mp low).resolve_left (not_le_of_gt (hres.resolve_left empty))
  have zlow := (min_le_iff.mp sm).resolve_left (not_le_of_gt hhead)
  have hb : 0≤b := VolumePaper.Ridge.basisCost_nonneg U
  have den : 0<(N:ℝ)*w+D*b := by positivity
  have core := (div_le_iff₀ den).mp zlow
  change b≤H*(N:ℝ)*w/(a*(g-l:ℕ)-H*D)
  apply (le_div_iff₀ gap).mpr
  nlinarith only [core]

#print axioms direct_converse_frame
#print axioms inverse_converse_frame
end VolumePaper.MultiEnd
