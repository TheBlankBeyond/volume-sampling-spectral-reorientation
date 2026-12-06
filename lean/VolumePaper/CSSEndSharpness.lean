import VolumePaper.PairEndBounds

namespace VolumePaper.CSSEnd
open Finset Filter VolumePaper.Model
open scoped Topology

/-- Failure of any larger CSS coefficient in the positive-definite
physical Gram game at six columns. The four smaller eigenvalues are all
(1+t)⁻¹, so the right side is exactly 3S-c(S-A). -/
theorem css_sharp_on_positive_gram {c : ℝ} (hc : 2/3<c) :
    ∃ t : ℝ, 0<t ∧
      let ev := matchedSpectrum (Fin.castLEEmb (by decide : 6-2≤6)) t
      ∃ O : Square 6, Orthogonal O ∧ ∀ I : Finset (Fin 6), I.card=2 →
        (12-3*c)/(1+t) < residual (orientation ev O) I := by
  classical
  let e : Fin (6-2) ↪ Fin 6 := Fin.castLEEmb (by decide)
  let v (t : ℝ) := matchedSpectrum e t
  have hY := matched_mean_limit (n:=6) (k:=2) (by decide) (matchedPositions e)
    (by simp [matchedPositions])
  have hY' : Tendsto (fun t => y (v t) 2) (𝓝[>] (0:ℝ)) (𝓝 12) := by
    change Tendsto (fun t => y (v t) 2) (𝓝[>] (0:ℝ)) (𝓝 ((4:ℝ)*(2+1))) at hY
    norm_num at hY
    exact hY
  have hR := (VolumePaper.PairEnd.divisible_matched_limits (n:=6) (by decide) (by decide)).1
  have hR' : Tendsto (fun t => rho (v t) 2) (𝓝[>] (0:ℝ)) (𝓝 (5/6)) := by
    convert hR using 2 <;> norm_num [v,e]
  have hX : Tendsto (fun t => x (v t) 2) (𝓝[>] (0:ℝ)) (𝓝 10) := by
    have h := hR'.mul hY'
    have E : (5/6:ℝ)*12=10 := by norm_num
    rw [E] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0<t := ht
    have hv : ∀ i, 0<v t i := by
      intro i
      unfold v matchedSpectrum
      apply inv_pos.mpr
      split <;> linarith
    change rho (v t) 2 * y (v t) 2 = _
    rw [rho,div_mul_cancel₀ _ (VolumePaper.Diffuse.y_pos (by decide) (v t) hv).ne']
  have rhs : Tendsto (fun t : ℝ => (12-3*c)/(1+t)) (𝓝[>] (0:ℝ)) (𝓝 (12-3*c)) := by
    have E : ContinuousAt (fun t : ℝ => (12-3*c)/(1+t)) 0 := by
      fun_prop (disch := norm_num)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds E.tendsto (s := Set.Ioi (0:ℝ))
  have eGap := (tendsto_order.mp (hX.sub rhs)).1 0 (by linarith only [hc])
  have ep : ∀ᶠ t : ℝ in 𝓝[>] 0, 0<t := self_mem_nhdsWithin
  obtain ⟨t,ht,htX⟩ := (ep.and eGap).exists
  refine ⟨t,ht,?_⟩
  change ∃ O : Square 6, Orthogonal O ∧ ∀ I : Finset (Fin 6), I.card=2 →
    (12-3*c)/(1+t) < residual (orientation (v t) O) I
  by_contra! bad
  have hbound : x (v t) 2 ≤ (12-3*c)/(1+t) := by
    unfold x
    refine csSup_le ?_ ?_
    · exact ⟨_,1,by simp [Orthogonal,Parseval],rfl⟩
    · rintro _ ⟨O,hO,rfl⟩
      obtain ⟨I,hI,hR⟩ := bad O hO
      let S : Set ℝ := {r | ∃ J : Finset (Fin 6), J.card=2 ∧ r=residual (orientation (v t) O) J}
      have hmem : residual (orientation (v t) O) I ∈ S := ⟨I,hI,rfl⟩
      have hb : BddBelow S :=
        (Set.finite_range fun J : Finset (Fin 6) => residual (orientation (v t) O) J).bddBelow.mono
          (by rintro _ ⟨J,_,rfl⟩; exact ⟨J,rfl⟩)
      exact (csInf_le hb hmem).trans hR
  change 0 < x (v t) 2 - (12-3*c)/(1+t) at htX
  linarith only [hbound,htX]

#print axioms css_sharp_on_positive_gram
end VolumePaper.CSSEnd
