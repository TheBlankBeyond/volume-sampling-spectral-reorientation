import VolumePaper.FixedEndPairBalancedRoot
import VolumePaper.FixedEndPairBalancedHead

namespace VolumePaper.FixedEnd.PairLocal
open Finset Filter
open scoped Topology BigOperators
noncomputable section

theorem count_frequency_bound (n : ℕ) (hn : 3≤n) :
    |(singletonCount n:ℝ)/(n:ℝ)-1/3|≤2/(3*(n:ℝ)) ∧
    |(doubleCount n:ℝ)/(n:ℝ)-1/3|≤2/(3*(n:ℝ)) := by
  obtain ⟨_,_,_,pl,pu,hl,hu⟩ := balanced_counts n hn
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have go (a : ℕ) (L : n≤3*a+2) (U : 3*a≤n+2) :
      |(a:ℝ)/(n:ℝ)-1/3|≤2/(3*(n:ℝ)) := by
    have L' : (n:ℝ)≤3*(a:ℝ)+2 := by exact_mod_cast L
    have U' : 3*(a:ℝ)≤(n:ℝ)+2 := by exact_mod_cast U
    rw [show (a:ℝ)/(n:ℝ)-1/3=(3*(a:ℝ)-(n:ℝ))/(3*(n:ℝ)) by field_simp [np.ne'],
      abs_div,abs_of_pos (by positivity : 0<3*(n:ℝ))]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith only [L'],by linarith only [U']⟩) (by positivity)
  exact ⟨go _ pl pu,go _ hl hu⟩

theorem make_balanced_sequence {k : ℕ→ℕ} {w : ∀ j,Fin (k j+2)→ℝ}
    (kp : ∀ j,1<k j) (hk : Tendsto k atTop atTop)
    (ord : ∀ j,Antitone (w j)) (wp : ∀ j i,0<w j i) (norm : ∀ j,∑i,w j i=1)
    (u0 : Tendsto (fun j => w j 0) atTop (𝓝 (1/2)))
    (v0 : Tendsto (fun j => w j 1) atTop (𝓝 (1/2))) :
    let L := fun j => makeBalancedLayout (show 0<k j by have := kp j; omega) (w j) (ord j)
    Tendsto (fun j => (L j).h) atTop (𝓝 (1/3)) ∧
    Tendsto (fun j => (L j).P) atTop (𝓝 (1/3)) ∧
    Tendsto (fun j => (L j).u) atTop (𝓝 (1/2)) ∧
    Tendsto (fun j => (L j).v) atTop (𝓝 (1/2)) ∧
    Tendsto (fun j => (L j).c/(L j).t) atTop (𝓝 0) ∧
    (∀j,0<(L j).t) := by
  let L := fun j => makeBalancedLayout (show 0<k j by have := kp j; omega) (w j) (ord j)
  have labels := fun j => make_balanced_labels (show 0<k j by have := kp j; omega) (w j) (ord j)
  have Ts : Tendsto (fun j => ((k j:ℝ)-1)) atTop atTop := by
    have K : Tendsto (fun j => (k j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
    apply tendsto_atTop.2
    intro M
    filter_upwards [tendsto_atTop.1 K (M+1)] with j hj
    linarith only [hj]
  have Ns : Tendsto (fun j => ((k j+2:ℕ):ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (fun j => show (k j:ℝ)-1≤((k j+2:ℕ):ℝ) by push_cast; linarith) Ts
  have zeroN : Tendsto (fun j => (2/3:ℝ)/((k j+2:ℕ):ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x:=(2/3:ℝ))).div_atTop Ns
  have reserve j := make_balanced_reserve (kp j) (w j) (ord j) (wp j) (norm j)
  refine ⟨?_,?_,?_,?_,?_,fun j => (reserve j).1⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [zeroN.eventually_lt_const he] with j je
    rw [Real.dist_eq,(labels j).2.1]
    exact (count_frequency_bound (k j+2) (by have := kp j; omega)).2.trans_lt (by
      convert je using 1 <;> ring)
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [zeroN.eventually_lt_const he] with j je
    rw [Real.dist_eq,(labels j).1]
    exact (count_frequency_bound (k j+2) (by have := kp j; omega)).1.trans_lt (by
      convert je using 1 <;> ring)
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp u0 ε he,Metric.tendsto_nhds.mp v0 ε he] with j uu vv
    rcases (labels j).2.2.1 with h|h
    · exact h.1 ▸ uu
    · exact h.1 ▸ vv
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [Metric.tendsto_nhds.mp u0 ε he,Metric.tendsto_nhds.mp v0 ε he] with j uu vv
    rcases (labels j).2.2.1 with h|h
    · exact h.2 ▸ vv
    · exact h.2 ▸ uu
  · exact squeeze_zero (fun j => div_nonneg (wp j _).le (reserve j).1.le) (fun j => (reserve j).2)
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop Ts)

#print axioms make_balanced_sequence
end
end VolumePaper.FixedEnd.PairLocal
