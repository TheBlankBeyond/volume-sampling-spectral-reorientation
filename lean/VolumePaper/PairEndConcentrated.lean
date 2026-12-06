import VolumePaper.PairEndLiftLimit

namespace VolumePaper.PairEnd
open Matrix Finset Filter VolumePaper.Model
open scoped BigOperators Topology

private theorem raw_tail_positive {d n : ℕ} (hd : d<n) (w : Fin n → ℝ) (hw : ∀i,0<w i)
    (hs : ∑i,w i=1) : 0<1-∑i : Fin d,w (Fin.castLE hd.le i) := by
  let e := Fin.castLEEmb hd.le
  let z : Fin n := ⟨d,hd⟩
  have hz : z∉univ.map e := by
    intro h
    obtain ⟨v,_,hv⟩ := mem_map.mp h
    have H : v.val=d := congrArg Fin.val hv
    omega
  have H := sum_lt_sum_of_subset (f:=w) (subset_univ (univ.map e)) (mem_univ z)
    hz (hw z) (fun i _ _ => (hw i).le)
  rw [sum_map,hs] at H
  exact sub_pos.mpr H

/-- Every fixed finite core with strict limiting pair slack lifts to a
uniform eventual physical lower bound along any positive ordered spectrum
with vanishing total mass outside its marked initial atoms. -/
theorem concentrated_core_lifts {d l : ℕ} (hl : 0<l)
    (n : ℕ → ℕ) (hN : Tendsto n atTop atTop) (hn : ∀j,2≤n j) (hd : ∀j,d<n j)
    (w : ∀j,Fin (n j) → ℝ) (hw : ∀j i,0<w j i)
    (hs : ∀j,∑i,w j i=1) (ord : ∀j,Antitone (w j))
    (a : Fin d → ℝ) (has : ∑i,a i=1)
    (hal : ∀i,Tendsto (fun j => w j (Fin.castLE (hd j).le i)) atTop (𝓝 (a i)))
    (U : RMat l d) (hU : Parseval U) (p : Fin l → ℝ) (hp : ∀i,0<p i) (hps : ∑i,p i=1)
    (K : ℝ) (strict :
      let C := U*diagonal a*Uᵀ
      ∀i j,K*(C i i*C j j-C i j*C j i)<C i i*p j+C j j*p i) :
    ∀ᶠ j in atTop, K*(n j:ℝ)≤x (fun i => (w j i)⁻¹) (n j-2) := by
  let A (j : ℕ) (i : Fin d) := w j (Fin.castLE (hd j).le i)
  let T (j) := 1-∑i,A j i
  let s (j) := reserveCount (n j) (T j)
  let r (j) := n j-s j
  let t (j) := T j/(s j:ℝ)
  let W (j) := (n j:ℝ)*t j
  let C (j : ℕ) := U*diagonal (A j)*Uᵀ
  let G := U*diagonal a*Uᵀ
  have npos (j) : 0<n j := by have := hn j; omega
  have np (j) : 0<(n j:ℝ) := by exact_mod_cast npos j
  have sp (j) : 0<s j := by dsimp [s,reserveCount]; omega
  have sR (j) : 0<(s j:ℝ) := by exact_mod_cast sp j
  have tpos (j) : 0<T j := raw_tail_positive (hd j) (w j) (hw j) (hs j)
  have tlim : Tendsto T atTop (𝓝 0) := by
    have H : Tendsto (fun j => ∑i,A j i) atTop (𝓝 (∑i,a i)) :=
      tendsto_finsetSum _ (fun i _ => hal i)
    rw [has] at H
    simpa [T] using (tendsto_const_nhds (x:=(1:ℝ))).sub H
  obtain ⟨frac,hW⟩ := reserve_rates hN npos T tpos tlim
  change Tendsto (fun j => (s j:ℝ)/(n j:ℝ)) atTop (𝓝 0) at frac
  have Wlim : Tendsto W atTop (𝓝 0) := by
    simpa only [W,t,mul_div_assoc] using hW
  obtain ⟨room,round⟩ := rounded_core_rate hN npos frac
  have rlim : Tendsto r atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [(tendsto_order.1 frac).2 (1/2) (by norm_num),hN.eventually
      (eventually_ge_atTop (2*B))] with j hj hB
    have h₁ := (div_lt_iff₀ (np j)).1 hj
    have h₂ : 2*(B:ℝ)≤n j := by exact_mod_cast hB
    have H : s j+B≤n j := by exact_mod_cast (show (s j:ℝ)+B≤n j by linarith only [h₁,h₂])
    dsimp only [r]; omega
  have rfrac : Tendsto (fun j => (r j:ℝ)/(n j:ℝ)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le round tendsto_const_nhds
    · intro j
      exact (div_le_div_iff_of_pos_right (np j)).2 (by exact_mod_cast (show 3*(r j/3)≤r j by omega))
    · intro j
      exact (div_le_one (np j)).2 (by exact_mod_cast Nat.sub_le (n j) (s j))
  obtain ⟨b,bs,bfrac,bpos⟩ := asymptotic_replication_counts hl p hp hps r rlim
  have bfrac' (i : Fin l) : Tendsto (fun j => (b j i:ℝ)/(n j:ℝ)) atTop (𝓝 (p i)) := by
    have H := (bfrac i).mul rfrac
    rw [mul_one] at H
    apply H.congr'
    filter_upwards [rlim.eventually (eventually_ge_atTop 1)] with j hj
    have h : (r j:ℝ)≠0 := by exact_mod_cast (show r j≠0 by omega)
    field_simp [h]
  have clim (i k : Fin l) : Tendsto (fun j => C j i k) atTop (𝓝 (G i k)) := by
    have entry (z : Fin d → ℝ) : (U*diagonal z*Uᵀ) i k=∑u,U i u*z u*U k u := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
    simp only [C,G,entry]
    exact tendsto_finsetSum _ (fun u _ => ((hal u).const_mul _).mul_const _)
  have allcost : ∀ᶠ j in atTop, ∀u v : Fin l,
      K*(n j:ℝ)≤finiteRepCost (t j) (b j u) (b j v) (C j u u) (C j v v) (C j u v) (C j v u) := by
    rw [Filter.eventually_all]
    intro u
    rw [Filter.eventually_all]
    intro v
    have pos : ∀ᶠ j in atTop, 0<W j ∧ 0<(b j u:ℝ)/n j ∧ 0<(b j v:ℝ)/n j ∧
        0≤C j u u ∧ 0≤C j v v ∧ C j u v*C j v u≤C j u u*C j v v := by
      filter_upwards [bpos] with j hj
      have H := weighted_covariance_psd U (A j) (fun _ => (hw j _).le) u v
      have HH := weighted_covariance_psd U (A j) (fun _ => (hw j _).le) v v
      exact ⟨mul_pos (np j) (div_pos (tpos j) (sR j)),div_pos (by exact_mod_cast hj u) (np j),
        div_pos (by exact_mod_cast hj v) (np j),H.1,HH.1,H.2⟩
    have H := limiting_pair_lower W _ _ _ _ _ _ Wlim (bfrac' u) (bfrac' v) (clim u u) (clim v v)
      (clim u v) (clim v u) pos (strict u v)
    filter_upwards [H] with j hj
    rw [finiteRepCost_scale (n j) _ _ _ _ _ _ _ (np j).ne',mul_comm K]
    exact mul_le_mul_of_nonneg_left hj.le (np j).le
  have sw : ∀ᶠ j in atTop,K*W j<1 :=
    (tendsto_order.1 (show Tendsto (fun j => K*W j) atTop (𝓝 0) by simpa using Wlim.const_mul K)).2 1 zero_lt_one
  filter_upwards [room,bpos,rlim.eventually (eventually_ge_atTop d),allcost,sw] with j hroom bj hrd hcj hsw
  let F : (Σ i : Fin l, Fin (b j i)) ≃ Fin (r j) := Fintype.equivOfCardEq (by simp [bs])
  have hsplit : r j+s j=n j := by dsimp only [r]; omega
  have H := ordered_atom_core_floor hsplit hrd (hn j) (sp j) (w j) (hw j) (hs j) (ord j) U hU
    (b j) bj F (K*(n j:ℝ)) hcj
  refine le_trans (le_min le_rfl ?_) H
  apply (le_div_iff₀ (tpos j)).2
  change K*((n j:ℝ)*(T j/(s j:ℝ)))<1 at hsw
  rw [←mul_div_assoc,←mul_div_assoc,div_lt_iff₀ (sR j),one_mul] at hsw
  nlinarith only [hsw]

end VolumePaper.PairEnd

