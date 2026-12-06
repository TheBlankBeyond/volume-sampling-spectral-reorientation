import VolumePaper.MultiEndActive
import VolumePaper.MultiEndReserve
import VolumePaper.MultiEndLabels
import VolumePaper.MultiEndPopulation

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Proposition 8.1 (M1) on the original ordered positive spectrum and
physical maximin. A zero-size reserve omits the harmonic term. All group
populations, spectral relabellings and orientations are constructed. -/
theorem inverse_comparison {k m r l g h t : ℕ}
    (hr : 1≤r) (hrk : r+l≤k) (hgl : l<g) (ht : 1≤t) (hth : t≤h)
    (hs : t*g≤m) (hN : h*g≤t*g+r)
    (v : Fin (k+m) → ℝ) (hv : ∀ i,0<v i) (horder : Antitone v)
    (U : RMat h t) (hU : Parseval U) :
    let s := t*g
    let N := h*g
    let K := s+r
    let a₀ : ℝ := (N:ℝ)*(K/N:ℕ)
    let D : ℝ := (N:ℝ)*((K+N-1)/N:ℕ) / v ⟨r-1,by omega⟩
    let w := (v ⟨k+s-1,by dsimp only [s]; omega⟩)⁻¹
    let L := min (a₀/D) (a₀*(g-l:ℕ)*basisCost U/((N:ℝ)*w+D*basisCost U))
    let reserve := ∑ i : Fin (k-r-l), (v ⟨r+i.val,by have := i.isLt; omega⟩)⁻¹
    (if k-r-l=0 then L else min ((k-r-l:ℕ)/reserve) L) ≤ x v k := by
  classical
  let s := t*g
  let N := h*g
  let K := s+r
  have hg : 0<g := by omega
  have ht' : 0<t := by omega
  have hhp : 0<h := by omega
  have sp : 0<s := Nat.mul_pos ht' hg
  have np : 0<N := Nat.mul_pos hhp hg
  have np' : (0:ℝ)<N := by exact_mod_cast np
  have hrn : r-1<k+m := by omega
  have hsn : k+s-1<k+m := by dsimp only [s]; omega
  let head := v ⟨r-1,hrn⟩
  let tail := v ⟨k+s-1,hsn⟩
  let w := tail⁻¹
  let weak := head⁻¹
  let a : ℝ := (N:ℝ)*(K/N:ℕ)
  let D : ℝ := (N:ℝ)*((K+N-1)/N:ℕ)/head
  let b := basisCost U
  let L : ℝ := min (a/D) (a*(g-l:ℕ)*b/((N:ℝ)*w+D*b))
  let p := k-r-l
  let u := l+(m-s)
  let V := ∑ i : Fin p,(v ⟨r+i.val,by have := i.isLt; dsimp [p] at *; omega⟩)⁻¹
  let E := inverseLabelEquiv hrk hs
  let activeV (j : Fin (s+r)) := v (E (.inl j))
  have heTail (j : Fin s) : activeV (j.castAdd r) = v ⟨k+j.val,by have := j.isLt; omega⟩ := by
    simp [activeV,E,inverseLabelEquiv,inverseLabel,show j.val<t*g from j.isLt]
  have heHead (j : Fin r) : activeV (j.natAdd s) = v ⟨j.val,by have := j.isLt; omega⟩ := by
    simp [activeV,E,inverseLabelEquiv,inverseLabel,Fin.val_natAdd,s]
  have heRes (i : Fin p) : v (E (.inr (i.castAdd u))) =
      v ⟨r+i.val,by have := i.isLt; dsimp [p] at *; omega⟩ := by
    have bound : i.val<k-r-l := i.isLt
    simp [E,inverseLabelEquiv,inverseLabel,bound]
  have hstrong (j : Fin s) : (activeV (j.castAdd r))⁻¹≤w := by
    rw [heTail]
    apply inv_anti₀ (hv _)
    apply horder
    change k+j.val≤k+s-1
    have := j.isLt
    omega
  have hweak (j : Fin r) : (activeV (j.natAdd s))⁻¹≤weak := by
    rw [heHead]
    apply inv_anti₀ (hv _)
    apply horder
    change j.val≤r-1
    have := j.isLt
    omega
  obtain ⟨q,⟨e⟩,hq,hpop⟩ := balanced_populations np hN
  have hK : N≤K := hN
  have ceilPos : 0<(K+N-1)/N := Nat.div_pos (by omega) np
  have ha : 0≤a := mul_nonneg np'.le (Nat.cast_nonneg _)
  have hD : 0<D := div_pos (mul_pos np' (by exact_mod_cast ceilPos)) (hv _)
  have hlower (i : Fin N) : a ≤ (Real.sqrt (N:ℝ))^2 * q i := by
    rw [Real.sq_sqrt np'.le]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hpop i).1) np'.le
  have hupper (i : Fin N) : weak*((Real.sqrt (N:ℝ))^2*q i) ≤ D := by
    rw [Real.sq_sqrt np'.le]
    change head⁻¹*((N:ℝ)*q i) ≤ ((N:ℝ)*((K+N-1)/N:ℕ))/head
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast (hpop i).2) np'.le) (hv _).le
  obtain ⟨O,hO,hgame⟩ := active_inverse_comparison U hU q hq e activeV (fun _ => hv _)
    (Real.sqrt_pos.mpr np') (inv_pos.mpr (hv _)) (inv_nonneg.mpr (hv _).le) ha hD
    hstrong hweak hlower hupper
  have active : ∃ O : Square (s+r), Orthogonal O ∧ ∀ J : Finset (Fin (s+r)),
      s≤J.card+l → L ≤ (principal (orientation activeV O)⁻¹ J)⁻¹.trace := by
    refine ⟨O,hO,?_⟩
    intro J hj
    have gj : g*t≤J.card+l := by simpa [s,Nat.mul_comm] using hj
    have h := hgame J gj
    change min (a/D) (a*(g-l:ℕ)*b/(w*(Real.sqrt N)^2+D*b)) ≤ _ at h
    simpa only [L,Real.sq_sqrt np'.le,mul_comm w (N:ℝ)] using h
  have lift (d : ℝ) (hd : 0<d) (hdV : d*V≤p) : min d L ≤ x v k := by
    apply reserve_lifts_active (r:=s+r) (p:=p) (u:=u) (s:=s) (l:=l) (by
      dsimp [p,u,s]; omega) (by omega) (by dsimp [u,s]; omega) E v hv d L hd
    · simpa only [heRes,V] using hdV
    · exact active
  change (if p=0 then L else min ((p:ℝ)/V) L) ≤ x v k
  split_ifs with hp
  · have hV : V=0 := by
      dsimp only [V]
      haveI : IsEmpty (Fin p) := ⟨fun i => by have := i.isLt; omega⟩
      simp
    have h := lift (1+|L|) (by positivity) (by rw [hp,hV]; simp)
    rwa [min_eq_right (by linarith only [le_abs_self L])] at h
  · have pp : 0<p := Nat.pos_of_ne_zero hp
    let i : Fin p := ⟨0,pp⟩
    have hV : 0<V := sum_pos (fun j _ => inv_pos.mpr (hv _)) ⟨i,mem_univ i⟩
    exact lift _ (div_pos (by exact_mod_cast pp) hV) (by rw [div_mul_cancel₀ _ hV.ne'])

#print axioms inverse_comparison
end VolumePaper.MultiEnd
