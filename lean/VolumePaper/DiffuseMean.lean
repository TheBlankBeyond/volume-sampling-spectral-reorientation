import VolumePaper.FrameModel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace VolumePaper.Diffuse
open Finset VolumePaper.Model
open scoped BigOperators

noncomputable def espOn {ι : Type*} (w : ι → ℝ) (s : Finset ι) (j : ℕ) : ℝ :=
  ∑ I ∈ s.powersetCard j, ∏ i ∈ I, w i

theorem esp_insert {ι : Type*} [DecidableEq ι] (w : ι → ℝ)
    {s : Finset ι} {i : ι} (hi : i ∉ s) (j : ℕ) :
    espOn w (insert i s) (j+1) = espOn w s (j+1) + w i * espOn w s j := by
  classical
  unfold espOn
  rw [powersetCard_succ_insert hi, sum_union, mul_sum]
  · congr 1
    rw [sum_image]
    · apply sum_congr rfl
      intro t ht
      exact prod_insert (fun h => hi ((mem_powersetCard.mp ht).1 h))
    · intro x hx y hy eq
      have hxn : i ∉ x := fun h => hi ((mem_powersetCard.mp hx).1 h)
      have hyn : i ∉ y := fun h => hi ((mem_powersetCard.mp hy).1 h)
      simpa [hxn,hyn] using congrArg (fun t : Finset ι => t.erase i) eq
  · apply disjoint_left.mpr
    intro t ht H
    obtain ⟨u,_,rfl⟩ := mem_image.mp H
    exact hi ((mem_powersetCard.mp ht).1 (mem_insert_self ..))

private theorem esp_nonneg {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s : Finset ι) (j : ℕ) : 0 ≤ espOn w s j :=
  sum_nonneg (fun _ _ => prod_nonneg (fun i _ => hw i))

/-- Weighted counting of one-element extensions, valid also beyond the dimension. -/
theorem esp_count {ι : Type*} (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (s : Finset ι) (j : ℕ) :
    (j+1:ℝ)*espOn w s (j+1) ≤ (∑ i ∈ s, w i)*espOn w s j := by
  classical
  induction s using Finset.induction_on generalizing j with
  | empty => simp [espOn, powersetCard_eq_empty.mpr (show (∅ : Finset ι).card < j+1 by simp)]
  | @insert i s hi ih =>
    rw [esp_insert w hi, sum_insert hi]
    cases j with
    | zero =>
      simpa [espOn, add_comm] using add_le_add_left (ih 0) (w i)
    | succ j =>
      rw [esp_insert w hi j]
      have A := ih (j+1)
      have B := mul_le_mul_of_nonneg_left (ih j) (hw i)
      have C := mul_nonneg (sq_nonneg (w i)) (esp_nonneg w hw s j)
      push_cast at *
      nlinarith only [A,B,C]

/-- The tail of a positive spectrum may omit any one distinguished eigenvalue. -/
noncomputable def tailSum {n : ℕ} (ev : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ z ∈ (univ.erase i), ev z

theorem diffuse_mean {n k : ℕ} (hk : 1 ≤ k) (hkn : k<n)
    (ev : Fin n → ℝ) (he : ∀ i, 0<ev i) (h : Fin n) :
    y ev k ≤ tailSum ev h + ev h * tailSum ev h / ((k:ℝ)*ev h + tailSum ev h) := by
  classical
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  let s := (univ : Finset (Fin n)).erase h
  let T := tailSum ev h
  let a := ev h
  have ha : 0<a := he h
  have ht : 0 ≤ T := sum_nonneg (fun i _ => (he i).le)
  have hki : 0 < (j:ℝ)+1 := by positivity
  have hden : 0 < ((j:ℝ)+1)*a+T := add_pos_of_pos_of_nonneg (mul_pos hki ha) ht
  have split (m : ℕ) : elementary ev (m+1) = espOn ev s (m+1) + a*espOn ev s m := by
    have H := esp_insert ev (show h ∉ s from notMem_erase h _) m
    simpa [s,a,elementary,espOn] using H
  have hpos : 0 < elementary ev (j+1) := by
    apply Finset.sum_pos (fun I _ => Finset.prod_pos (fun i _ => he i))
    exact powersetCard_nonempty.mpr (by simpa using (show j+1≤n by omega))
  have h1 : ((j:ℝ)+1)*espOn ev s (j+1) ≤ T*espOn ev s j := esp_count ev (fun i => (he i).le) s j
  have h2 := esp_count ev (fun i => (he i).le) s (j+1)
  change (((j+1:ℕ):ℝ)+1)*espOn ev s (j+1+1) ≤ T*espOn ev s (j+1) at h2
  push_cast at h2
  have F : 0 ≤ ((j:ℝ)+1+1)*a+T := by positivity
  unfold y
  change ((↑(j+1:ℕ):ℝ)+1)*elementary ev (j+1+1)/elementary ev (j+1) ≤
    T+a*T/((↑(j+1:ℕ):ℝ)*a+T)
  push_cast
  rw [div_le_iff₀ hpos,add_div' _ _ _ hden.ne',div_mul_eq_mul_div,le_div_iff₀ hden,
    split (j+1),split j]
  have A := mul_le_mul_of_nonneg_right h2 hden.le
  have B := mul_le_mul_of_nonneg_left h1 (mul_nonneg ha.le F)
  nlinarith only [A,B]

#print axioms diffuse_mean
end VolumePaper.Diffuse
