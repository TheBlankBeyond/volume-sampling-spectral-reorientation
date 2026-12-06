import VolumePaper.FixedCompactGap
import VolumePaper.FixedSmallContrast
import VolumePaper.FixedBetaTwo
import VolumePaper.FixedLargeContrast

namespace VolumePaper.Design
open VolumePaper.Model VolumePaper.MatchedRay Filter Set Matrix
open scoped Topology

theorem beta_at_least_one {d : ℕ} (hd : 0<d) : 1≤beta d := by
  let U : Square d := 1
  have hU : Parseval U := by simp [U,Parseval]
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have hl := uniform_law hd U hU
  have hs : basisCost U=d := by
    obtain ⟨J,hJ,_,hb⟩ := exists_min_basis U (ProjectorLimit.parseval_hasBasis U hU)
    have hg : gram U J = 1 := by
      have hrow : (rows U J).transpose = U.submatrix id Subtype.val := by
        simp [rows,U,Matrix.transpose_submatrix]
      change rows U J * (rows U J).transpose = _
      rw [hrow,rows]
      change U.submatrix (Subtype.val : J → Fin d) (Equiv.refl (Fin d)) *
        (1 : Square d).submatrix (Equiv.refl (Fin d)) Subtype.val = _
      rw [Matrix.mul_submatrix_one]
      ext i j
      simp [U,Matrix.one_apply,Subtype.coe_inj]
    rw [hb,hg,inv_one,Matrix.trace_one]
    simpa [hJ]
  have H := le_csSup (designValues_bddAbove d)
    (show basisCost (Real.sqrt d • U) ∈ designValues d from ⟨d,_,_,hl,rfl⟩)
  rw [basisCost_scale U (Real.sqrt_pos.2 hd').ne',Real.sq_sqrt hd'.le,hs,inv_mul_cancel₀ hd'.ne'] at H
  exact H

noncomputable def fixedTarget (d : ℕ) (side : Bool) : ℝ :=
  if side then (1+beta d)/(1+(d:ℝ)) else beta d/(d:ℝ)

theorem fixed_contrast_iff {d : ℕ} (hd : 0<d) (hβd : beta d<(d:ℝ))
    (side : Bool) (t : ℕ → ℝ) (ht : ∀ n, 0<t n) :
    Tendsto (fun n => fixedPair d n side (t n)) atTop (𝓝 (fixedTarget d side)) ↔
      Tendsto (fun n : ℕ => (n:ℝ)*t n) atTop (𝓝 0) := by
  constructor
  · intro hlim
    have hD : 0<(d:ℝ) := by exact_mod_cast hd
    have hβ : 0<beta d := zero_lt_one.trans_le (beta_at_least_one hd)
    have hL : fixedTarget d side < 1 := by
      cases side
      · exact (div_lt_one hD).2 hβd
      · exact (div_lt_one (show 0<1+(d:ℝ) by positivity)).2 (by linarith)
    apply tendsto_order.2
    refine ⟨fun a ha => Filter.Eventually.of_forall (fun n => ha.trans_le
       (mul_nonneg (Nat.cast_nonneg _) (ht n).le)),?_⟩
    intro a ha
    let L := fixedTarget d side
    let h := (1+L)/2
    have hLh : L<h := by dsimp [L,h] at *; linarith
    have hh1 : h<1 := by dsimp [L,h] at *; linarith
    let A := max a (h*(d:ℝ)/(1-h))+1
    have haA : a≤A := by dsimp [A]; have := le_max_left a (h*(d:ℝ)/(1-h)); linarith
    have hA : 0<A := ha.trans_le haA
    have hAh : h≤A/(A+(d:ℝ)) := by
      apply (le_div_iff₀ (by positivity)).2
      have hb : h*(d:ℝ)/(1-h)≤A := by
        dsimp [A]
        have := le_max_right a (h*(d:ℝ)/(1-h))
        linarith
      have H := (div_le_iff₀ (sub_pos.mpr hh1)).1 hb
      nlinarith only [H]
    obtain ⟨ε,hε,Hg⟩ := fixed_compact_gap hd hβ hβd ha haA
    have havoid := (tendsto_order.1 hlim).2 (min h (L+ε)) (lt_min hLh (by linarith))
    filter_upwards [eventually_ge_atTop (d+d),Hg,havoid] with n hn Hn hsmall
    by_contra! hnt
    by_cases hupper : (n:ℝ)*t n≤A
    · have hb := Hn (t n) (ht n) hnt hupper
      have hlt := hsmall.trans_le (min_le_right h (L+ε))
      cases side
      · exact (not_lt_of_ge hb.1) hlt
      · exact (not_lt_of_ge hb.2) hlt
    · let e : Fin d ↪ Fin n := Fin.castLEEmb (by omega)
      have hb := VolumePaper.FixedMatched.matched_large_contrast
        (show n-d+d=n by omega) hd (by omega : d≤n-d) e (ht n)
      have hnr : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
      have he : t n/(t n+(d:ℝ)/n) = ((n:ℝ)*t n)/((n:ℝ)*t n+d) := by
        field_simp [hnr.ne', (add_pos (ht n) (div_pos hD hnr)).ne',
          (add_pos (mul_pos hnr (ht n)) hD).ne']
        <;> ring
      have htfrac : A/(A+(d:ℝ)) ≤ t n/(t n+(d:ℝ)/n) := by
        rw [he]
        apply (div_le_div_iff₀ (add_pos hA hD) (add_pos (mul_pos hnr (ht n)) hD)).2
        nlinarith only [mul_nonneg hD.le (sub_nonneg.mpr (le_of_not_ge hupper))]
      have hlt := hsmall.trans_le (min_le_left h (L+ε))
      have hlow : h≤fixedPair d n side (t n) := by
        cases side
        · exact hAh.trans (htfrac.trans (by
            simpa [fixedPair,dif_pos (show d≤n by omega),e] using hb.1))
        · exact hAh.trans (htfrac.trans (by
            simpa [fixedPair,dif_pos (show d≤n by omega),e] using hb.2))
      exact (not_lt_of_ge hlow) hlt
  · intro H
    cases side
    · exact (fixed_at_small_contrast hd t ht H).1
    · exact (fixed_at_small_contrast hd t ht H).2

/-- The fixed-count matched result, including strict contrast characterization
in both games, provided the strict design comparison has been proved. -/
theorem fixed_matched_of_beta_gap
    (hgap : ∀ d : ℕ, 2≤d → beta d<(d:ℝ)) :
    (∀ d : ℕ, 2≤d →
      (Tendsto (fun n : ℕ => fixedInfimum d n false) atTop (𝓝 (beta d/(d:ℝ))) ∧
        Tendsto (fun n : ℕ => fixedInfimum d n true) atTop (𝓝 ((1+beta d)/(1+(d:ℝ)))) ∧
        ∀ (side : Bool) (t : ℕ → ℝ), (∀ n, 0<t n) →
          (Tendsto (fun n => fixedPair d n side (t n)) atTop (𝓝 (fixedTarget d side)) ↔
            Tendsto (fun n : ℕ => (n:ℝ)*t n) atTop (𝓝 0)))) ∧
    fixedTarget 2 false=2/3 ∧ fixedTarget 2 true=7/9 := by
  constructor
  · intro d hd
    exact ⟨(fixed_infima_limits (by omega)).1,(fixed_infima_limits (by omega)).2,
      fun side t ht => fixed_contrast_iff (by omega) (hgap d hd) side t ht⟩
  · unfold fixedTarget
    norm_num [beta_two]

end VolumePaper.Design
