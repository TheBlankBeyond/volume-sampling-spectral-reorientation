import VolumePaper.GrowingHeadEnd
import Mathlib.Algebra.Order.Floor.Semiring

namespace VolumePaper.ExpansionSpectralMean
open Filter
open scoped Topology

noncomputable def poolSize (k : ℕ) (A : ℝ) : ℕ :=
  ⌈(k:ℝ) / Real.sqrt ((k:ℝ)*A)⌉₊

theorem pool_size_bounds {k : ℕ} {A : ℝ} (hk : 1≤k) (hA : 0<A) :
    let δ := Real.sqrt ((k:ℝ)*A)
    let N := poolSize k A
    (0 < N) ∧ ((k:ℝ)/(N:ℝ) ≤ δ) ∧ ((N:ℝ)*A ≤ δ+A) ∧
      (δ<1 → k<N) := by
  dsimp only
  let δ := Real.sqrt ((k:ℝ)*A)
  have hK : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hp : 0 < (k:ℝ)*A := mul_pos hK hA
  have hd : 0 < δ := Real.sqrt_pos.mpr hp
  have hs : δ^2 = (k:ℝ)*A := Real.sq_sqrt hp.le
  have hQ : 0 < (k:ℝ)/δ := div_pos hK hd
  have hn : 0 < poolSize k A := Nat.lt_ceil.mpr (by simpa only [Nat.cast_zero] using hQ)
  have hN : 0 < (poolSize k A : ℝ) := by exact_mod_cast hn
  have lower : (k:ℝ)/δ ≤ (poolSize k A : ℝ) := Nat.le_ceil _
  have upper : (poolSize k A : ℝ) < (k:ℝ)/δ+1 := Nat.ceil_lt_add_one hQ.le
  have id : (k:ℝ)/δ*A = δ := by
    field_simp [hd.ne']
    nlinarith only [hs]
  refine ⟨hn, ?_, ?_, ?_⟩
  · exact (div_le_iff₀ hN).mpr (by linarith only [(div_le_iff₀ hd).mp lower])
  · linarith only [mul_le_mul_of_nonneg_right upper.le hA.le,id]
  · intro hh
    change k < ⌈(k:ℝ)/δ⌉₊
    apply Nat.lt_ceil.mpr
    exact (lt_div_iff₀ hd).mpr (by nlinarith only [mul_pos hK (sub_pos.mpr hh)])

/-- The pool size in the growing-head proof is eventually admissible and
its sharp transfer multiplier tends to one. Only the matrix pool
inequality itself is an additional hypothesis at this point. -/
theorem pool_multiplier_limit (k : ℕ → ℕ) (A : ℕ → ℝ)
    (hk : ∀ i, 1 ≤ k i) (hA : ∀ i, 0 < A i)
    (td : Tendsto (fun i => (k i : ℝ)*A i) atTop (𝓝 0)) :
    let N i := poolSize (k i) (A i)
    (∀ᶠ i in atTop, k i < N i) ∧
      Tendsto (fun i => (1+Real.sqrt ((N i:ℝ)*A i))^2 /
        (1-Real.sqrt ((k i:ℝ)/(N i:ℝ)))^2) atTop (𝓝 1) := by
  let N i := poolSize (k i) (A i)
  let δ i := Real.sqrt ((k i:ℝ)*A i)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp td
  have hAt : Tendsto A atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds td
      (fun i => (hA i).le) (fun i => ?_)
    have hi : (1:ℝ)≤k i := by exact_mod_cast hk i
    simpa using mul_le_mul_of_nonneg_right hi (hA i).le
  have ht₁ : Tendsto (fun i => (k i:ℝ)/(N i:ℝ)) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
      (fun i => by positivity) (fun i => (pool_size_bounds (hk i) (hA i)).2.1)
  have ht₂ : Tendsto (fun i => (N i:ℝ)*A i) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using hδ.add hAt)
      (fun i => mul_nonneg (Nat.cast_nonneg _) (hA i).le) ?_
    exact fun i => (pool_size_bounds (hk i) (hA i)).2.2.1
  have s₁ : Tendsto (fun i => Real.sqrt ((k i:ℝ)/(N i:ℝ))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp ht₁
  have s₂ : Tendsto (fun i => Real.sqrt ((N i:ℝ)*A i)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp ht₂
  constructor
  · filter_upwards [(tendsto_order.mp hδ).2 1 (by norm_num)] with i hi
    exact (pool_size_bounds (hk i) (hA i)).2.2.2 hi
  · have htop := ((tendsto_const_nhds (x := (1:ℝ))).add s₂).pow 2
    have hbot := ((tendsto_const_nhds (x := (1:ℝ))).sub s₁).pow 2
    simpa using htop.div hbot (by norm_num)

#print axioms pool_multiplier_limit

end VolumePaper.ExpansionSpectralMean
