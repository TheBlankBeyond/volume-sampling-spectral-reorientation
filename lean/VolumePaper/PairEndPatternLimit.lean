import VolumePaper.PairEndPatterns

namespace VolumePaper.PairEnd
open Matrix Finset Filter VolumePaper.Model
open scoped BigOperators Topology

theorem pattern_limit (C : ℕ → Square 3) (m : ℕ → Fin 3 → ℝ) (V T : ℕ → ℝ)
    {A : Square 3} {u v t : ℝ} (hC : ∀i j,Tendsto (fun k => C k i j) atTop (𝓝 (A i j)))
    (hm : ∀g,Tendsto (fun j => m j g) atTop (𝓝 u)) (hv : Tendsto V atTop (𝓝 v))
    (ht : Tendsto T atTop (𝓝 t))
    (H : ∀ᶠ j in atTop,∃l z : Region, BadPair (T j)
      (regionDiag (C j) (m j) (V j) l) (regionDiag (C j) (m j) (V j) z)
      (regionOff (C j) (m j) l z)) :
    ∃l z : Region,BadPair t (regionDiag A (fun _ => u) v l) (regionDiag A (fun _ => u) v z)
      (regionOff A (fun _ => u) l z) := by
  have freq := H.frequently
  rw [frequently_exists] at freq
  obtain ⟨l,hl⟩ := freq
  rw [frequently_exists] at hl
  obtain ⟨z,hz⟩ := hl
  have diag (l : Region) : Tendsto (fun j => regionDiag (C j) (m j) (V j) l) atTop
      (𝓝 (regionDiag A (fun _ => u) v l)) := by
    cases l with
    | none => exact hv
    | some g => exact (hC g g).add (hm g)
  have off : Tendsto (fun j => regionOff (C j) (m j) l z) atTop (𝓝 (regionOff A (fun _ => u) l z)) := by
    cases l with
    | none => exact tendsto_const_nhds
    | some g =>
      cases z with
      | none => exact tendsto_const_nhds
      | some k =>
        by_cases e : g=k
        · simpa only [regionOff,if_pos e] using
            (tendsto_const_nhds (x:=(0:ℝ))).max ((hC g g).sub (hm g))
        · simpa only [regionOff,if_neg e] using hC g k
  exact ⟨l,z,le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds ht (hz.mono fun _ h => h.cap),
    le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds (ht.mul (diag l)) (hz.mono fun _ h => h.first),
    le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds (ht.mul (diag z)) (hz.mono fun _ h => h.second),
    le_of_tendsto_of_tendsto_of_frequently ((diag l).add (diag z))
      (ht.mul (((diag l).mul (diag z)).sub (off.pow 2))) (hz.mono fun _ h => h.pair)⟩

theorem strict_patterns_impossible {T a u V s e₀ : ℝ} (C : Square 3)
    (hM : Cover.PhysicalMerit T a u V s e₀) (hu : 0≤u) (hua : u≤a)
    (hden : 0≤e₀+2*u*s+3*u^2) (hC : ∀g,0≤C g g ∧ C g g≤a)
    (hX : ∀i j,i≠j → 2*(s+3*u)*((C i i+u)*(C j j+u)-(C i j)^2)≤
      (e₀+2*u*s+3*u^2)*((C i i+u)+(C j j+u))) (l z : Region) :
    ¬BadPair T (regionDiag C (fun _ => u) V l) (regionDiag C (fun _ => u) V z)
      (regionOff C (fun _ => u) l z) := by
  rcases l with _|g <;> rcases z with _|k
  · exact BadPair.secondary_impossible hM.secondary
  · intro H
    exact BadPair.mixed_impossible (add_le_add_left (hC k).2 u) hM.mixed H.swap
  · exact BadPair.mixed_impossible (add_le_add_left (hC g).2 u) hM.mixed
  · by_cases eq : g=k
    · subst k
      have hz : |-(min (C g g) u)|≤u := by
        rw [abs_neg,abs_of_nonneg (le_min (hC g).1 hu)]
        exact min_le_right .. 
      have e : max 0 (C g g-u)=C g g+(-(min (C g g) u)) := by
        rcases le_total (C g g) u with h|h <;> simp [h,sub_eq_add_neg]
      simpa only [regionDiag,regionOff,if_pos rfl,e] using
        BadPair.same_impossible (hC g).1 (hC g).2 hu hua hz hM.same
    · simpa only [regionDiag,regionOff,if_neg eq] using
        BadPair.cross_impossible hden (hX g k eq) hM.cross

end VolumePaper.PairEnd
