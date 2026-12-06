import VolumePaper.GrowingHeadPhysicalLower
import VolumePaper.GrowingHeadPoolLimit
import VolumePaper.DesignRounding

namespace VolumePaper.ExpansionSpectralMean
open Matrix Filter Finset VolumePaper.Model VolumePaper.Design
open scoped Topology
noncomputable section

theorem growing_head_normalized_liminf (k m : ℕ → ℕ)
    (hk : ∀ i,1≤k i) (a : ∀ i,Fin (k i+m i) → ℝ) (ha : ∀ i j,0<a i j)
    (order : ∀ i,Antitone (a i)) (A : ℕ → ℝ) (hA : ∀ i,0<A i)
    (cap : ∀ i (j : Fin (m i)), a i (j.natAdd (k i))≤A i)
    (mass : ∀ i,(∑ j : Fin (m i),a i (j.natAdd (k i)))=1)
    (diffuse : Tendsto (fun i => (k i:ℝ)*A i) atTop (𝓝 0))
    (L : ℕ → ℝ) (hL : ∀ i,L i=a i ⟨k i-1,by have := hk i; omega⟩)
    (sep : Tendsto (fun i => L i/beta (k i)) atTop atTop) :
    ∀ c<1, ∀ᶠ i in atTop, c≤x (a i) (k i)/(1+beta (k i)) := by
  let N (i : ℕ) := poolSize (k i) (A i)
  let δ (i : ℕ) := Real.sqrt ((k i:ℝ)*A i)
  have td : Tendsto δ atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp diffuse
  have ta : Tendsto A atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds diffuse (fun i => (hA i).le)
    intro i
    have ki : (1:ℝ)≤k i := by exact_mod_cast hk i
    simpa using mul_le_mul_of_nonneg_right ki (hA i).le
  have tn : Tendsto (fun i => (N i:ℝ)*A i) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using td.add ta) (fun i => mul_nonneg (Nat.cast_nonneg _) (hA i).le) ?_
    exact fun i => (pool_size_bounds (hk i) (hA i)).2.2.1
  have rat : Tendsto (fun i => (k i:ℝ)/(N i:ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds td
      (fun i => by positivity) (fun i => (pool_size_bounds (hk i) (hA i)).2.1)
  have sqrtRat : Tendsto (fun i => Real.sqrt ((k i:ℝ)/(N i:ℝ))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp rat
  let η (i : ℕ) := (1-(2*(N i:ℝ)-(k i:ℝ))*A i)/(N i:ℝ)
  let R (i : ℕ) := 1-(2*(N i:ℝ)-(k i:ℝ))*A i
  have tR : Tendsto R atTop (𝓝 1) := by
    have t := (tendsto_const_nhds (x := (1:ℝ))).sub ((tn.const_mul 2).sub diffuse)
    change Tendsto (fun i => 1-(2*((N i:ℝ)*A i)-(k i:ℝ)*A i)) atTop
      (𝓝 (1-(2*0-0))) at t
    convert t using 1
    · ext i; dsimp [R]; ring
    · norm_num
  have eventuallyN : ∀ᶠ i in atTop,k i<N i ∧ N i<k i+m i ∧ 0<R i := by
    filter_upwards [td.eventually_lt_const (show (0:ℝ)<1 by norm_num),
      tn.eventually_lt_const (show (0:ℝ)<1 by norm_num),
      tR.eventually_const_lt (show (0:ℝ)<1 by norm_num)] with i hδ hNA hR
    have big : (1:ℝ)≤(m i:ℝ)*A i := by
      simpa [mass i] using sum_le_sum (s:=(univ : Finset (Fin (m i)))) (fun j _ => cap i j)
    refine ⟨(pool_size_bounds (hk i) (hA i)).2.2.2 hδ,?_,hR⟩
    have hn : (N i:ℝ)<m i := lt_of_mul_lt_mul_right (hNA.trans_le big) (hA i).le
    have inat : N i<m i := by exact_mod_cast hn
    omega
  let z (i : ℕ) := η i*B (N i) (k i)/beta (k i)
  have ht : Tendsto z atTop (𝓝 1) := by
    let G (i : ℕ) := R i*(1-Real.sqrt ((k i:ℝ)/(N i:ℝ)))^2
    have tg : Tendsto G atTop (𝓝 1) := by
      simpa [G] using tR.mul ((tendsto_const_nhds (x := (1:ℝ))).sub sqrtRat |>.pow 2)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tg tR
    · filter_upwards [eventuallyN] with i hi
      have bp : 0<beta (k i) := (zero_lt_one.trans_le (beta_at_least_one (hk i)))
      have hp : 0<(N i:ℝ) := by exact_mod_cast (show 0<N i by omega)
      have e : (Real.sqrt (N i:ℝ)-Real.sqrt (k i:ℝ))^2/(N i:ℝ)=
          (1-Real.sqrt ((k i:ℝ)/(N i:ℝ)))^2 := by
        rw [Real.sqrt_div (Nat.cast_nonneg _)]
        have pr := Real.sqrt_pos.mpr hp
        rw [show 1-Real.sqrt (k i:ℝ)/Real.sqrt (N i:ℝ)=
          (Real.sqrt (N i:ℝ)-Real.sqrt (k i:ℝ))/Real.sqrt (N i:ℝ) by field_simp [pr.ne']]
        rw [div_pow,Real.sq_sqrt hp.le]
      have lo := (design_round hi.1).1
      have g : G i = η i*(Real.sqrt (N i:ℝ)-Real.sqrt (k i:ℝ))^2 := by
        dsimp only [G]
        rw [←e]
        change R i*((Real.sqrt (N i:ℝ)-Real.sqrt (k i:ℝ))^2/(N i:ℝ)) =
          (R i/(N i:ℝ))*((Real.sqrt (N i:ℝ)-Real.sqrt (k i:ℝ))^2)
        ring
      rw [g]
      apply (le_div_iff₀ bp).mpr
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left lo (div_nonneg hi.2.2.le hp.le)
    · filter_upwards [eventuallyN] with i hi
      have bp : 0<beta (k i) := zero_lt_one.trans_le (beta_at_least_one (hk i))
      have hp : 0<(N i:ℝ) := by exact_mod_cast (show 0<N i by omega)
      apply (div_le_iff₀ bp).mpr
      have u := mul_le_mul_of_nonneg_left (design_round hi.1).2 (div_nonneg hi.2.2.le hp.le)
      change (R i/(N i:ℝ))*B (N i) (k i)≤_ at u ⊢
      convert u using 1
      field_simp [hp.ne']
  let u (i : ℕ) := z i/(1+z i*(L i/beta (k i))⁻¹)
  have tu : Tendsto u atTop (𝓝 1) := by
    have zero := tendsto_inv_atTop_zero.comp sep
    simpa [u] using ht.div ((tendsto_const_nhds (x := (1:ℝ))).add (ht.mul zero)) (by norm_num)
  have hbase : Tendsto (fun i => 1-(k i:ℝ)*A i) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub diffuse
  intro c hc
  filter_upwards [eventuallyN,tu.eventually_const_lt hc,hbase.eventually_const_lt hc] with i hi uz base
  have bp : 0<beta (k i) := zero_lt_one.trans_le (beta_at_least_one (hk i))
  have Lp : 0<L i := by rw [hL]; exact ha _ _
  have hz : u i*beta (k i)=(η i*B (N i) (k i))/(1+η i*B (N i) (k i)/L i) := by
    dsimp only [u,z]
    rw [show η i*B (N i) (k i)/beta (k i)*(L i/beta (k i))⁻¹=
      η i*B (N i) (k i)/L i by field_simp [bp.ne', Lp.ne']]
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ bp.ne']
  have b := growing_head_lower_worst_frame (by have := hk i; omega : 0<k i) hi.1 hi.2.1 (a i) (ha i)
    (order i) (A i) (hA i).le (cap i) (mass i) (sub_pos.mp hi.2.2)
  change 1-(k i:ℝ)*A i+η i*B (N i) (k i)/(1+η i*B (N i) (k i)/
    a i ⟨k i-1,by have := hk i; omega⟩)≤x (a i) (k i) at b
  rw [←hL i,←hz] at b
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [b, base, mul_le_mul_of_nonneg_right uz.le bp.le]

#print axioms growing_head_normalized_liminf

end
end VolumePaper.ExpansionSpectralMean
