import VolumePaper.CampaignIV

open Finset
namespace VolumePaper

/-- The normalized rank recursion, with the complete stationarity and
projection hypotheses visible. The indices are precisely the positive row
marginals. The old rank norm was divided out, so x is the new-to-old ratio. -/
theorem fourth_power_step {n : ℕ} (q p P g : Fin n → ℝ) (d D x : ℝ)
    (hd : 1 < d) (hD : d ≤ D) (hx : 0 < x)
    (hq : ∀ i, 0 < q i) (hp : ∀ i, 0 ≤ p i) (hP : ∀ i, 0 < P i)
    (qs : ∑ i, q i = 1) (ps : ∑ i, p i = 1) (ds : ∑ i, P i ≤ D)
    (stationary : ∀ i, d*x*q i = x*p i + (d-1)*q i*g i)
    (projected : ∀ i, g i ≤ 1 - p i / P i) :
    D*x ≤ D-1 := by
  by_cases low : d*x ≤ d-1
  · have hpos : 0 ≤ 1-x := by
      by_contra! h
      nlinarith only [low, mul_pos (by linarith : 0 < d) (show 0 < x-1 by linarith)]
    nlinarith only [low, mul_nonneg (sub_nonneg.mpr hD) hpos]
  let L := 1-d*x/(d-1)
  let H := x/(d-1)
  let r := fun i => p i/q i
  have hd' : 0 < d-1 := by linarith
  have hL : L < 0 := by
    change 1-d*x/(d-1) < 0
    have hu : 1 < d*x/(d-1) := (lt_div_iff₀ hd').2 (by linarith)
    linarith
  have hH : 0 < H := div_pos hx hd'
  have moments (i) : q i*r i = p i := by
    dsimp [r]
    field_simp [ne_of_gt (hq i)]
  have bound (i) : p i/P i ≤ L+H*r i := by
    have projected' := mul_le_mul_of_nonneg_left (projected i) (mul_pos hd' (hq i)).le
    have st := stationary i
    apply (mul_le_mul_iff_right₀ (mul_pos hd' (hq i))).mp
    have expand : ((d-1)*q i)*(L+H*r i) = (d-1)*q i - d*x*q i + x*p i := by
      dsimp [L,H,r]
      field_simp [ne_of_gt hd', ne_of_gt (hq i)]
    rw [expand]
    nlinarith only [projected', st]
  have ppos (i) : 0 < p i := by
    by_contra! h
    have he := le_antisymm h (hp i)
    have hbi := bound i
    simp [he,r] at hbi
    linarith
  have pos (i) : 0 < L+H*r i := (div_pos (ppos i) (hP i)).trans_le (bound i)
  have mean : ∑ i, q i*r i = 1 := by simpa only [moments] using ps
  have Lsum : ∑ i, q i*(L+H*r i) = L+H := by
    have eqn (i) : q i*(L+H*r i) = q i*L + (q i*r i)*H := by ring
    simp only [eqn,sum_add_distrib,←sum_mul,mean,qs,one_mul]
  have exists_i : ∃ i, (0:ℝ) < q i := by
    by_contra! h
    have hzero (i) := (le_antisymm (h i) (hq i).le)
    simp [hzero] at qs
  obtain ⟨i,hi⟩ := exists_i
  have hsumpos : 0 < L+H := by
    rw [← Lsum]
    exact lt_of_lt_of_le (mul_pos hi (pos i))
      (single_le_sum (fun k _ => (mul_pos (hq k) (pos k)).le) (mem_univ i))
  have lower := VolumeCampaignIV.stationary_jensen q r L H (fun k => (hq k).le)
    qs mean hL hH hsumpos pos
  have upper (i) : q i*(r i/(L+H*r i)) ≤ P i := by
    rw [←mul_div_assoc,moments,div_le_iff₀ (pos i)]
    simpa [mul_comm] using (div_le_iff₀ (hP i)).mp (bound i)
  have combined := (div_le_iff₀ hsumpos).mp (lower.trans ((sum_le_sum (fun i _ => upper i)).trans ds))
  have id : L+H = 1-x := by
    dsimp [L,H]
    field_simp [ne_of_gt hd']
    <;> ring
  rw [id] at combined
  linarith only [combined]

/-- A recursion with the two available dimension ceilings telescopes exactly at
any chosen splitting rank. This is the final discrete step in the ordinary
fourth-power bound. -/
theorem split_rank_estimate (a : ℕ → ℝ) (k s d : ℕ) (hs : 1 ≤ s) (hsd : s ≤ d)
    (base : a 1 ≤ 1)
    (spherical : ∀ j, 1 ≤ j → j < s →
      a (j+1) ≤ a j*(1-2/(((j:ℝ)+1)*((j:ℝ)+2))))
    (ambient : ∀ j, s ≤ j → j < d →
      a (j+1) ≤ a j*(1-1/((k:ℝ)+(j:ℝ)+1))) :
    a d ≤ (((s:ℝ)+2)/(3*(s:ℝ))) * (((k:ℝ)+s)/((k:ℝ)+d)) := by
  have first (j : ℕ) (hj : 1 ≤ j) (hjs : j ≤ s) : a j ≤ ((j:ℝ)+2)/(3*(j:ℝ)) := by
    induction j, hj using Nat.le_induction with
    | base => norm_num; exact base
    | succ j hj ih =>
      have hj0 : (0:ℝ) < j := by exact_mod_cast hj
      have hfactor : 0 ≤ 1-2/(((j:ℝ)+1)*((j:ℝ)+2)) := by
        have hd' : 0 < ((j:ℝ)+1)*((j:ℝ)+2) := by positivity
        exact sub_nonneg.mpr ((div_le_one hd').2
          (by nlinarith only [hj0,sq_nonneg (j:ℝ)]))
      calc
        _ ≤ _ := spherical j hj (by omega)
        _ ≤ _ := mul_le_mul_of_nonneg_right (ih (by omega)) hfactor
        _ = _ := by
          push_cast
          field_simp
          <;> ring
  have hs0 : (0:ℝ) < s := by exact_mod_cast hs
  have second (j : ℕ) (hj : s ≤ j) (hjd : j ≤ d) :
      a j ≤ (((s:ℝ)+2)/(3*(s:ℝ)))*(((k:ℝ)+s)/((k:ℝ)+j)) := by
    induction j, hj using Nat.le_induction with
    | base => simpa [ne_of_gt (show (0:ℝ)<k+s by positivity)] using first s hs (le_refl _)
    | succ j hj ih =>
      have hj0 : (0:ℝ) < j := by exact_mod_cast (lt_of_lt_of_le (by omega : 0<s) hj)
      have hfac : 0 ≤ 1-1/((k:ℝ)+(j:ℝ)+1) := by
        exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < (k:ℝ)+(j:ℝ)+1)).2
          (by linarith [show (0:ℝ) ≤ k by positivity]))
      calc
        _ ≤ _ := ambient j hj (by omega)
        _ ≤ _ := mul_le_mul_of_nonneg_right (ih (by omega)) hfac
        _ = _ := by
          push_cast
          field_simp
          <;> ring
  exact second d hsd (le_refl _)

#print axioms fourth_power_step
#print axioms split_rank_estimate
end VolumePaper
