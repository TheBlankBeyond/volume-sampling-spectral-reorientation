import VolumePaper.GrowingHeadLowerLimit

namespace VolumePaper.ExpansionSpectralMean
open Matrix Filter Finset VolumePaper.Model VolumePaper.Design
open scoped Topology

/-- The normalized physical asymptotic from the established protecting
orientation and a single remaining finite weighted-pool comparison. -/
theorem growing_head_residual_of_pool_upper (k m : ℕ → ℕ)
    (hk : ∀ i,1≤k i) (a : ∀ i,Fin (k i+m i) → ℝ) (ha : ∀ i j,0<a i j)
    (order : ∀ i,Antitone (a i)) (A : ℕ → ℝ) (hA : ∀ i,0<A i)
    (cap : ∀ i (j : Fin (m i)), a i (j.natAdd (k i))≤A i)
    (mass : ∀ i,(∑ j : Fin (m i),a i (j.natAdd (k i)))=1)
    (diffuse : Tendsto (fun i => (k i:ℝ)*A i) atTop (𝓝 0))
    (L : ℕ → ℝ) (hL : ∀ i,L i=a i ⟨k i-1,by have := hk i; omega⟩)
    (sep : Tendsto (fun i => L i/beta (k i)) atTop atTop)
    (upper : ∀ i N : ℕ, k i<N →
      x (a i) (k i)≤1+beta (k i)*((1+Real.sqrt ((N:ℝ)*A i))^2/
        (1-Real.sqrt ((k i:ℝ)/(N:ℝ)))^2)) :
    Tendsto (fun i => x (a i) (k i)/(1+beta (k i))) atTop (𝓝 1) := by
  let N i := poolSize (k i) (A i)
  let r i := (1+Real.sqrt ((N i:ℝ)*A i))^2/(1-Real.sqrt ((k i:ℝ)/(N i:ℝ)))^2
  obtain ⟨hn,hr⟩ := pool_multiplier_limit k A hk hA diffuse
  have floor := growing_head_normalized_liminf k m hk a ha order A hA cap mass diffuse L hL sep
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨b,hcb,hb⟩ := exists_between hc
    exact (floor b hb).mono (fun _ h => hcb.trans_le h)
  · intro c hc
    filter_upwards [hn,hr.eventually_lt_const hc] with i hi hr'
    have p : 0<beta (k i) := zero_lt_one.trans_le (beta_at_least_one (hk i))
    have b := upper i (N i) hi
    apply (div_lt_iff₀ (by positivity)).mpr
    exact b.trans_lt (by nlinarith only [hc,mul_lt_mul_of_pos_left hr' p])

#print axioms growing_head_residual_of_pool_upper

end VolumePaper.ExpansionSpectralMean
