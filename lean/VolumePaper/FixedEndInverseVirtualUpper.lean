import VolumePaper.FixedEndInverseGame
import VolumePaper.FixedEndInverseDistinct

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology Classical
noncomputable section

/-- Every growing sequence of physical Parseval frames has k distinct
observations with inverse ridge score below any strict ordinary-law threshold.
The frame and its row leverage may vary arbitrarily with dimension. -/
theorem inverse_virtual_upper {r k : ℕ} (n : ℕ → ℕ) (hn : ∀ i,0<n i)
    (hk : ∀ i,k≤n i) (hgrows : Tendsto n atTop atTop)
    (U : ∀ i,RMat (n i) r) (hU : ∀ i,Parseval (U i))
    (s : ℝ) (hs : 0<s) (B : Square r) (C : ℝ) (hC : inverseGame k s B<C) :
    ∀ᶠ i in atTop, ∃ e : Fin k ↪ Fin (n i),
      inverseRidge s B ((Real.sqrt (n i:ℝ) • U i).submatrix e id)<C := by
  obtain ⟨H,hG,hH⟩ := exists_between hC
  let loss (t : ℝ) := (1+(r:ℝ)*t)*H+((1+(r:ℝ)*t)-1)*r/s
  have hcont : Continuous loss := by unfold loss; fun_prop
  have hlim : ∀ᶠ t in 𝓝 (0:ℝ),loss t<C := hcont.continuousAt.tendsto.eventually_lt_const
    (by simpa [loss] using hH)
  obtain ⟨ε,he,hsmall⟩ := ((hlim.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (0:ℝ)∈𝓝[>] (0:ℝ))).exists
  have hp : 0<ε := hsmall
  let c := 1+(r:ℝ)*ε
  have hc : 1≤c := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hp.le)
  let t (i : ℕ) (j : Fin (n i)) := ((n i):ℝ)⁻¹+ε*∑ a,(U i j a)^2
  have ht (i j) : 0<t i j := add_pos_of_pos_of_nonneg (inv_pos.mpr (by exact_mod_cast hn i))
    (mul_nonneg hp.le (sum_nonneg (fun a _ => sq_nonneg _)))
  have good := clipped_inverse_words n hn hgrows U hU ε hp (inverseRidge s B)
    (inverse_ridge_continuous s hs B) H (fun _ w W iso => inverse_game_word s hs B w W iso H hG)
  filter_upwards [good] with i hi
  obtain ⟨f,hf,hcost⟩ := hi
  obtain ⟨e,eb⟩ := inverse_distinct_filling (hk i) (hn i) (U i) s hs B (t i) (ht i) c hc f hf
  refine ⟨e,eb.trans_lt ?_⟩
  apply lt_of_lt_of_le _ he.le
  exact add_lt_add_left (mul_lt_mul_of_pos_left hcost (zero_lt_one.trans_le hc)) _

/-- Uniformity over the full physical Stiefel manifold, with no common
bound on the leverage of individual rows. -/
theorem inverse_virtual_uniform_upper {r k : ℕ} (n : ℕ → ℕ) (hn : ∀ i,0<n i)
    (hk : ∀ i,k≤n i) (hgrows : Tendsto n atTop atTop)
    (s : ℝ) (hs : 0<s) (B : Square r) (C : ℝ) (hC : inverseGame k s B<C) :
    ∀ᶠ i in atTop, ∀ U : RMat (n i) r,Parseval U → ∃ e : Fin k ↪ Fin (n i),
      inverseRidge s B ((Real.sqrt (n i:ℝ) • U).submatrix e id)<C := by
  by_contra bad
  obtain ⟨σ,hσ,fail⟩ := extraction_of_frequently_atTop (Filter.not_eventually.mp bad)
  have pick i : ∃ U : RMat (n (σ i)) r,Parseval U ∧
      ∀ e : Fin k ↪ Fin (n (σ i)), C≤ inverseRidge s B ((Real.sqrt (n (σ i):ℝ) • U).submatrix e id) := by
    have z := fail i
    push_neg at z
    exact z
  choose U hU lose using pick
  obtain ⟨i,e,hi⟩ := (inverse_virtual_upper (n ∘ σ) (fun i => hn _) (fun i => hk _)
    (hgrows.comp hσ.tendsto_atTop) U hU s hs B C hC).exists
  exact (lose i e).not_gt hi

end
end VolumePaper.FixedEnd

