import VolumePaper.DiffusePhysical

namespace VolumePaper.Diffuse
open Finset VolumePaper.Model
open scoped BigOperators
noncomputable section

theorem y_pos {n k : ℕ} (hk : k<n) (ev : Fin n → ℝ) (he : ∀ i, 0<ev i) : 0<y ev k := by
  have H (j : ℕ) (hj : j≤n) : 0 < elementary ev j := by
    apply sum_pos (fun I _ => prod_pos (fun i _ => he i))
    exact powersetCard_nonempty.mpr (by simpa using hj)
  exact div_pos (mul_pos (by positivity) (H _ (by omega))) (H _ hk.le)

theorem tailSum_zero {n : ℕ} (ev : Fin (n+1) → ℝ) :
    tailSum ev 0 = ∑ i : Fin n, ev i.succ := by
  have H := sum_erase_add (univ : Finset (Fin (n+1))) ev (mem_univ 0)
  rw [Fin.sum_univ_succ (n := n)] at H
  change ∑ i ∈ univ.erase 0, ev i = _
  linarith

/-- Finite conclusions of the diffuse-tail theorem for positive ordered spectra. -/
theorem diffuse_finite {n k : ℕ} (hk : 1≤k) (hkn : k<n+2)
    (ev : Fin (n+2) → ℝ) (he : ∀ i, 0<ev i) (hs : Antitone ev) :
    let a := ev 0
    let b := ev 1
    let T := ∑ i : Fin (n+1), ev i.succ
    let D := T-((k:ℝ)-1)*b
    1-(k:ℝ)*b/T ≤ rho ev k ∧
      (0<D → D+(a-b)*D/((k:ℝ)*a+D) ≤ x ev k ∧
        y ev k ≤ T+a*T/((k:ℝ)*a+T)) := by
  let a := ev 0
  let b := ev 1
  let T := ∑ i : Fin (n+1), ev i.succ
  let K := (k:ℝ)
  let D := T-(K-1)*b
  have ha : 0<a := he _
  have hb : 0<b := he _
  have hab : b≤a := hs (Fin.zero_le _)
  have ht : 0<T := sum_pos (fun i _ => he _) univ_nonempty
  have hk' : 1≤K := by dsimp [K]; exact_mod_cast hk
  have hk0 : 0≤K := by linarith
  have hdt : D≤T := sub_le_self _ (mul_nonneg (sub_nonneg.mpr hk') hb.le)
  have hyd : 0<y ev k := y_pos hkn ev he
  have hx : 0≤rho ev k := div_nonneg (x_nonneg ev he) hyd.le
  have hy : y ev k ≤ T+a*T/(K*a+T) := by
    simpa only [tailSum_zero] using diffuse_mean hk hkn ev he 0
  have low (hd : 0<D) : D+(a-b)*D/(K*a+D) ≤ x ev k := diffuse_numerator hkn ev he hs D rfl hd
  refine ⟨?_,fun hd => ⟨low hd,hy⟩⟩
  change 1-K*b/T ≤ rho ev k
  by_cases h : 0 < 1-K*b/T
  · have hdiff : 0<T-K*b := by
      have HH : K*b/T < 1 := by linarith
      have H := (div_lt_iff₀ ht).mp HH
      linarith
    have hd : 0<D := by dsimp [D]; linarith
    have hd1 : 0<K*a+D := add_pos_of_nonneg_of_pos (mul_nonneg hk0 ha.le) hd
    have hd2 : 0<K*a+T := add_pos_of_nonneg_of_pos (mul_nonneg hk0 ha.le) ht
    apply (le_div_iff₀ hyd).2
    apply le_trans (mul_le_mul_of_nonneg_left hy h.le)
    apply le_trans _ (low hd)
    have hdcmp : (a-b)*D/(K*a+T) ≤ (a-b)*D/(K*a+D) :=
      div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hab) hd.le) hd1 (by linarith)
    apply le_trans _ (add_le_add_right hdcmp D)
    rw [show (1-K*b/T)*(T+a*T/(K*a+T)) = (D-b)*(K*a+T+a)/(K*a+T) by
      dsimp [D]; field_simp; ring]
    rw [add_div' _ _ _ hd2.ne',div_le_div_iff_of_pos_right hd2]
    have HH := mul_nonneg hb.le (sub_nonneg.mpr hdt)
    nlinarith only [HH,mul_nonneg hb.le (mul_nonneg hk0 ha.le),mul_nonneg hb.le ha.le]
  · exact (le_of_not_gt h).trans hx

#print axioms diffuse_finite
end
end VolumePaper.Diffuse
