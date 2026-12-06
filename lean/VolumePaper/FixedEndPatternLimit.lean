import VolumePaper.FixedEndPatterns

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology Classical
noncomputable section

def wordCount {m k : ℕ} (f : Fin k → Fin m) (j : Fin m) : ℕ :=
  (univ.filter (fun a => f a=j)).card

/-- A repeated tuple and its integer count vector give exactly the same
matrix of total information. -/
theorem word_count_gram {m k r : ℕ} (W : RMat m r) (f : Fin k → Fin m) :
    (W.submatrix f id)ᵀ*W.submatrix f id=
      Wᵀ*diagonal (fun j => (wordCount f j:ℝ))*W := by
  ext a b
  let h := fun l : Fin k => W (f l) a*W (f l) b
  have hs : (∑ j : Fin m, ∑ l∈univ.filter (fun a => f a=j), h l)=∑ l,h l :=
    sum_fiberwise_of_maps_to (fun l _ => mem_univ (f l)) _
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [transpose_apply,Matrix.mul_diagonal,submatrix_apply,id_eq]
  change (∑ l,h l)=_
  rw [← hs]
  apply sum_congr rfl
  intro j _
  have eq : (∑ l∈univ.filter (fun a => f a=j), h l)=∑ _l∈univ.filter (fun a => f a=j),
      W j a*W j b := sum_congr rfl (fun l hl => by simp [h,(mem_filter.mp hl).2])
  rw [eq]
  simp [wordCount]
  ring

/-- Along convergent pile loads, every finite count pattern has the correct
limiting posterior score, uniformly from below, even at singular words. -/
theorem pile_pattern_limit {ι : Type*} {l : Filter ι} {r m k : ℕ}
    (W : RMat m r) (p : Fin m → ℝ) (hp : ∀ j, 0<p j)
    (D : Square r) (hD : D.PosSemidef) (Dn : ι → Square r) (hd : Tendsto Dn l (𝓝 D))
    (hDn : ∀ᶠ i in l, (Dn i).PosDef)
    (t : ι → Fin m → ℝ) (ht : ∀ j, Tendsto (fun i => t i j) l (𝓝 (p j)))
    (A : ι → ℝ) (ha : Tendsto A l (𝓝 0)) (C : ℝ)
    (hc : ∀ f : Fin k → Fin m, let X := W.submatrix f id
      (D+Xᵀ*X).PosDef → C<(D+Xᵀ*X)⁻¹.trace) :
    ∀ᶠ i in l, ∀ f : Fin k → Fin m,
      let c := fun j => (wordCount f j:ℝ)
      let g := fun j => p j*c j/(t i j-(c j-1)*A i)
      C<(Dn i+Wᵀ*diagonal g*W)⁻¹.trace := by
  let Z (f : Fin k → Fin m) := D+(W.submatrix f id)ᵀ*W.submatrix f id
  let c (f : Fin k → Fin m) (j) : ℝ := wordCount f j
  let g (i) (f : Fin k → Fin m) (j) := p j*c f j/(t i j-(c f j-1)*A i)
  let M (i) (f : Fin k → Fin m) := Dn i+Wᵀ*diagonal (g i f)*W
  apply finite_pattern_lower (l := l) M Z _ _ _ C hc
  · intro f
    have den (j) : Tendsto (fun i => t i j-(c f j-1)*A i) l (𝓝 (p j)) := by
      simpa using (ht j).sub ((tendsto_const_nhds (x := c f j-1)).mul ha)
    have he := Filter.eventually_all.mpr (fun j => (den j).eventually_const_lt (hp j))
    filter_upwards [hDn,he] with i hi hpos
    have dpos : (diagonal (g i f)).PosSemidef := posSemidef_diagonal_iff.mpr
      (fun j => div_nonneg (mul_nonneg (hp j).le (Nat.cast_nonneg _)) (hpos j).le)
    exact hi.add_posSemidef (dpos.conjTranspose_mul_mul_same W)
  · intro f
    have gg : Tendsto (fun i => g i f) l (𝓝 (c f)) := tendsto_pi_nhds.mpr
      (fun j => pile_information_weight (fun i => t i j) A (hp j) (ht j) ha (wordCount f j))
    have series : Continuous (fun z : Fin m → ℝ => Wᵀ*diagonal z*W) := by
      apply Continuous.matrix_mul _ continuous_const
      exact continuous_const.matrix_mul continuous_id.matrix_diagonal
    simpa only [M,Z,word_count_gram,c,Function.comp_def] using hd.add (series.continuousAt.tendsto.comp gg)
  · intro f
    exact hD.add (Matrix.posSemidef_conjTranspose_mul_self _)

end
end VolumePaper.FixedEnd
