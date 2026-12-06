import VolumePaper.PairEndBounds
import Mathlib.Algebra.Order.Floor.Semiring

namespace VolumePaper.PairEnd
open Filter
open scoped Topology

noncomputable def reserveCount (n : ℕ) (T : ℝ) : ℕ := ⌈(n:ℝ)*Real.sqrt T⌉₊+1

/-- The reserve is negligible in dimension, and also dominates the residual
mass when both quantities are normalized by ambient dimension. -/
theorem reserve_rates {n : ℕ → ℕ} (hN : Tendsto n atTop atTop) (hn : ∀ j, 0<n j)
    (T : ℕ → ℝ) (ht : ∀ j, 0<T j) (hT : Tendsto T atTop (𝓝 0)) :
    let a := fun j => reserveCount (n j) (T j)
    Tendsto (fun j => (a j:ℝ)/(n j:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun j => (n j:ℝ)*T j/(a j:ℝ)) atTop (𝓝 0) := by
  let a := fun j => reserveCount (n j) (T j)
  have ha (j) : 0<(a j:ℝ) := by dsimp [a,reserveCount]; positivity
  have hnp (j) : 0<(n j:ℝ) := by exact_mod_cast hn j
  have hNr : Tendsto (fun j => (n j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hs : Tendsto (fun j => Real.sqrt (T j)) atTop (𝓝 0) := by simpa using hT.sqrt
  have hfrac := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop hNr
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun j => Real.sqrt (T j)+2/(n j:ℝ)) atTop (𝓝 0) by simpa using hs.add hfrac)
      (fun j => div_nonneg (ha j).le (hnp j).le)
    intro j
    have hu := Nat.ceil_lt_add_one (mul_nonneg (hnp j).le (Real.sqrt_nonneg (T j)))
    apply (div_le_iff₀ (hnp j)).2
    change (↑(⌈(n j:ℝ)*Real.sqrt (T j)⌉₊+1):ℝ) ≤ _
    push_cast
    rw [add_mul,div_mul_cancel₀ _ (hnp j).ne']
    linarith
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun j => div_nonneg (mul_nonneg (hnp j).le (ht j).le) (ha j).le)
    intro j
    have hlo : (n j:ℝ)*Real.sqrt (T j) ≤ (a j:ℝ) := by
      dsimp [a,reserveCount]; push_cast; linarith only [Nat.le_ceil ((n j:ℝ)*Real.sqrt (T j))]
    apply (div_le_iff₀ (ha j)).2
    nlinarith only [mul_le_mul_of_nonneg_right hlo (Real.sqrt_nonneg (T j)),
      congrArg (fun z : ℝ => (n j:ℝ)*z) (Real.sq_sqrt (ht j).le)]

/-- Removing a vanishing fraction of coordinates and rounding the core
down to a multiple of three preserves its full asymptotic dimension. -/
theorem rounded_core_rate {n a : ℕ → ℕ} (hN : Tendsto n atTop atTop) (hn : ∀ j, 0<n j)
    (ha : Tendsto (fun j => (a j:ℝ)/(n j:ℝ)) atTop (𝓝 0)) :
    (∀ᶠ j in atTop, a j + 4 ≤ n j) ∧
    Tendsto (fun j => (↑(3*((n j-a j)/3)):ℝ)/(n j:ℝ)) atTop (𝓝 1) := by
  have hnp (j) : 0<(n j:ℝ) := by exact_mod_cast hn j
  have hNr : Tendsto (fun j => (n j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have room : ∀ᶠ j in atTop, a j+4≤n j := by
    filter_upwards [(tendsto_order.1 ha).2 (1/2) (by norm_num),hN.eventually (eventually_ge_atTop 8)] with j hj h8
    have h₁ := (div_lt_iff₀ (hnp j)).1 hj
    have h₂ : 8≤(n j:ℝ) := by exact_mod_cast h8
    exact_mod_cast (show (a j:ℝ)+4 ≤ (n j:ℝ) by linarith)
  refine ⟨room,?_⟩
  have low : Tendsto (fun j => 1-(a j:ℝ)/(n j:ℝ)-2/(n j:ℝ)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub ha).sub
      ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop hNr)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [room] with j hj
    have he : n j≤3*((n j-a j)/3)+a j+2 := by omega
    have he' : (n j:ℝ)≤(↑(3*((n j-a j)/3)):ℝ)+(a j:ℝ)+2 := by exact_mod_cast he
    apply (le_div_iff₀ (hnp j)).2
    rw [sub_mul,sub_mul,one_mul,div_mul_cancel₀ _ (hnp j).ne',div_mul_cancel₀ _ (hnp j).ne']
    linarith
  · exact .of_forall (fun j => (div_le_one (hnp j)).2 (by exact_mod_cast
      (show 3*((n j-a j)/3) ≤ n j by omega)))

end VolumePaper.PairEnd

