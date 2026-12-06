import VolumePaper.PairEndReplicate
import VolumePaper.PairEndRates

namespace VolumePaper.PairEnd
open Finset Filter
open scoped Topology BigOperators

/-- Integral replication counts sum to the available number of rows. Every
count differs from its target by at most the fixed number of groups. -/
theorem replication_counts {r : ℕ} (hr : 0<r) (p : Fin r → ℝ) (hp : ∀i,0≤p i)
    (hs : ∑i,p i=1) (n : ℕ) :
    ∃ b : Fin r → ℕ, (∑i,b i)=n ∧ ∀i, |(b i:ℝ)-p i*n|≤r := by
  let a (i : Fin r) := ⌊p i*n⌋₊
  let m := ∑i,a i
  have hP : ∑i,p i*(n:ℝ)=(n:ℝ) := by rw [←sum_mul,hs,one_mul]
  have lo (i : Fin r) : (a i:ℝ)≤p i*n := Nat.floor_le (mul_nonneg (hp i) (by positivity))
  have hi (i : Fin r) : p i*n<(a i:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : m≤n := by
    have := sum_le_sum (s:=(univ : Finset (Fin r))) (fun i _ => lo i)
    rw [hP] at this
    exact_mod_cast this
  have hg : (n:ℝ)≤m+r := by
    have := sum_le_sum (s:=(univ : Finset (Fin r))) (fun i _ => (hi i).le)
    simpa [hP,sum_add_distrib,m] using this
  let j : Fin r := ⟨0,hr⟩
  let b (i : Fin r) := a i + (if i=j then n-m else 0)
  have hb (i : Fin r) : a i≤b i ∧ b i≤a i+(n-m) := by
    dsimp [b]; split <;> omega
  have gap : (↑(n-m):ℝ)≤r := by rw [Nat.cast_sub hm]; linarith only [hg]
  have hr1 : (1:ℝ)≤r := by exact_mod_cast hr
  refine ⟨b,?_,?_⟩
  · simp [b,sum_add_distrib,←show m=∑i,a i from rfl,Nat.add_sub_of_le hm]
  · intro i
    obtain ⟨h₁,h₂⟩ := hb i
    have h₁' : (a i:ℝ)≤b i := by exact_mod_cast h₁
    have h₂' : (b i:ℝ)≤a i+(↑(n-m):ℝ) := by exact_mod_cast h₂
    exact abs_le.mpr ⟨by linarith only [hi i,h₁',hr1],by linarith only [lo i,h₂',gap]⟩

/-- On any diverging sequence of finite core dimensions, all fixed strictly
positive proportions admit genuine positive row groups eventually. -/
theorem asymptotic_replication_counts {r : ℕ} (hr : 0<r) (p : Fin r → ℝ) (hp : ∀i,0<p i)
    (hs : ∑i,p i=1) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
    ∃ b : ℕ → Fin r → ℕ, (∀j,∑i,b j i=n j) ∧
      (∀i,Tendsto (fun j => (b j i:ℝ)/n j) atTop (𝓝 (p i))) ∧
      ∀ᶠ j in atTop, ∀i,0<b j i := by
  choose b sum bound using fun j => replication_counts hr p (fun i => (hp i).le) hs (n j)
  have hN : Tendsto (fun j => (n j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hN' : ∀ᶠ j in atTop, 0<(n j:ℝ) := hN.eventually_gt_atTop 0
  have h0 := (tendsto_const_nhds (x:=(r:ℝ))).div_atTop hN
  have lim (i : Fin r) : Tendsto (fun j => (b j i:ℝ)/n j) atTop (𝓝 (p i)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (show Tendsto (fun j => p i-(r:ℝ)/n j) atTop (𝓝 (p i)) by simpa using tendsto_const_nhds.sub h0)
      (show Tendsto (fun j => p i+(r:ℝ)/n j) atTop (𝓝 (p i)) by simpa using tendsto_const_nhds.add h0) ?_ ?_
    · filter_upwards [hN'] with j hj
      have H := (abs_le.mp (bound j i)).1
      field_simp
      linarith only [H]
    · filter_upwards [hN'] with j hj
      have H := (abs_le.mp (bound j i)).2
      field_simp
      linarith only [H]
  refine ⟨b,sum,lim,?_⟩
  rw [Filter.eventually_all]
  intro i
  filter_upwards [(tendsto_order.1 (lim i)).1 0 (hp i)] with j hj
  exact_mod_cast (pos_of_mul_pos_left (show 0<(b j i:ℝ)*(n j:ℝ)⁻¹ by simpa [div_eq_mul_inv] using hj)
    (by positivity))

end VolumePaper.PairEnd

