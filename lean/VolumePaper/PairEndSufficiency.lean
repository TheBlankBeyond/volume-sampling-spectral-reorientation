import VolumePaper.PairEndReserve
import VolumePaper.PairEndRates

namespace VolumePaper.PairEnd
open VolumePaper.Model Finset Filter
open scoped Topology BigOperators

/-- Full sufficiency direction of the unrestricted inverse rigidity theorem.
The inverse tail can have arbitrary internal scales. The reserve has size
ceil(n sqrt(tail mass))+1 and is equalized in the same orthogonal orientation
that protects all pairs in the remaining near-full-dimensional core. -/
theorem inverse_equal_atoms_sufficient {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hkpos : ∀ j, 0<k j) (w : ∀ j, Fin (k j+2) → ℝ) (hw : ∀ j i, 0<w j i)
    (hs : ∀ j, ∑ i, w j i=1) (ord : ∀ j, Antitone (w j))
    (h₀ : Tendsto (fun j => w j 0) atTop (𝓝 (1/2)))
    (h₁ : Tendsto (fun j => w j 1) atTop (𝓝 (1/2))) :
    Tendsto (fun j => rho (fun i => (w j i)⁻¹) (k j)) atTop (𝓝 (2/3)) := by
  let n (j) := k j+2
  let b (j) := w j 0
  let c (j) := w j 1
  let T (j) := 1-b j-c j
  let a (j) := reserveCount (n j) (T j)
  let r (j) := n j-a j
  let m (j) := 3*(r j/3)
  let t (j) := T j/((a j:ℝ)*b j)
  let W (j) := (n j:ℝ)*T j/(a j:ℝ)
  let V (j) := (m j:ℝ)*t j
  let P (j) := (b j)⁻¹*((m j:ℝ)/(n j:ℝ))*((2*V j+4)/((V j)^2+4*V j+3))
  change Tendsto b _ _ at h₀
  change Tendsto c _ _ at h₁
  have hN : Tendsto n atTop atTop := tendsto_atTop_mono (fun j => by dsimp [n]; omega) hk
  have hnp (j) : 0<n j := by dsimp [n]; omega
  have hNR (j) : 0<(n j:ℝ) := by exact_mod_cast hnp j
  have hb (j) : 0<b j := hw _ _
  have ha (j) : 0<(a j:ℝ) := by dsimp [a,reserveCount]; positivity
  have ht (j) : 0<T j := by
    letI : Nonempty (Fin (k j)) := ⟨⟨0,hkpos j⟩⟩
    have mass := hs j
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at mass
    have tail := sum_pos (s:=(univ : Finset (Fin (k j)))) (fun i _ => hw j i.succ.succ) univ_nonempty
    change w j 0+(w j 1+∑ i : Fin (k j),w j i.succ.succ)=1 at mass
    dsimp only [T,b,c]; linarith
  have hT : Tendsto T atTop (𝓝 0) := by
    convert ((tendsto_const_nhds (x:=(1:ℝ))).sub h₀).sub h₁ using 1 <;> norm_num
  obtain ⟨frac,hW⟩ := reserve_rates hN hnp T ht hT
  change Tendsto (fun j => (a j:ℝ)/(n j:ℝ)) atTop (𝓝 0) at frac
  change Tendsto W atTop (𝓝 0) at hW
  obtain ⟨room,fracM⟩ := rounded_core_rate hN hnp frac
  change Tendsto (fun j => (m j:ℝ)/(n j:ℝ)) atTop (𝓝 1) at fracM
  have hV : Tendsto V atTop (𝓝 0) := by
    have H := (fracM.mul hW).div h₀ (by norm_num)
    norm_num at H
    apply H.congr
    intro j
    change ((m j:ℝ)/(n j:ℝ)*((n j:ℝ)*T j/(a j:ℝ)))/(b j) =
      (m j:ℝ)*(T j/((a j:ℝ)*b j))
    field_simp [(hNR j).ne',(ha j).ne',(hb j).ne']
  have hP : Tendsto P atTop (𝓝 (8/3:ℝ)) := by
    have u := (hV.const_mul 2).add_const 4
    have v := ((hV.pow 2).add (hV.const_mul 4)).add_const 3
    convert ((h₀.inv₀ (by norm_num)).mul fracM).mul (u.div v (by norm_num)) using 1 <;> norm_num
  have pref : Tendsto (fun j => (n j:ℝ)/((k j:ℝ)+1)) atTop (𝓝 1) := by
    have H : Tendsto (fun j => (k j:ℝ)+1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hk).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
    have M := (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop H)
    rw [add_zero] at M
    apply M.congr
    intro j
    dsimp only [n]
    push_cast
    field_simp [show (k j:ℝ)+1≠0 by positivity]; ring
  let lower (j) := min (P j) 4*(b j*c j)*((n j:ℝ)/((k j:ℝ)+1))
  have hlow : Tendsto lower atTop (𝓝 (2/3)) := by
    convert ((hP.min (tendsto_const_nhds (x:=(4:ℝ)))).mul (h₀.mul h₁)).mul pref using 1 <;> norm_num
  let R (j) := rho (fun i => (w j i)⁻¹) (k j)
  have HE : lower ≤ᶠ[atTop] R := by
    filter_upwards [room,(tendsto_order.1 hW).2 (1/4) (by norm_num)] with j hj hsmall
    have hna : r j+a j=n j := by dsimp [r]; omega
    have hrr : 4≤r j := by dsimp [r]; omega
    have haa : 0<a j := by dsimp [a,reserveCount]; omega
    have base := ordered_reserve_lower hna hrr haa (w j) (hw j) (hs j) (ord j)
    change min ((b j)⁻¹*PairSharp.F (m j) (t j)) ((a j:ℝ)/T j) ≤
      x (fun i => (w j i)⁻¹) (n j-2) at base
    have hxn : n j-2=k j := by dsimp [n]; omega
    rw [hxn] at base
    have scale : P j*(n j:ℝ)=(b j)⁻¹*PairSharp.F (m j) (t j) := by
      dsimp only [P,V,PairSharp.F]
      have hden : (m j:ℝ)^2*(t j)^2+4*m j*t j+3 =
          ((m j:ℝ)*t j)^2+4*(m j*t j)+3 := by ring
      rw [hden]
      field_simp [(hNR j).ne'] <;> ring
    have small : 4*(n j:ℝ) ≤ (a j:ℝ)/T j := by
      apply (le_div_iff₀ (ht j)).2
      have h := (div_lt_iff₀ (ha j)).1 hsmall
      linarith
    have hx : min (P j) 4*(n j:ℝ) ≤ x (fun i => (w j i)⁻¹) (k j) :=
      (le_min ((mul_le_mul_of_nonneg_right (min_le_left ..) (hNR j).le).trans_eq scale)
        ((mul_le_mul_of_nonneg_right (min_le_right ..) (hNR j).le).trans small)).trans base
    have he := (two_weight_esp (w j) (hw j) (hs j) 0 1 (by
      intro eq; have h := congrArg Fin.val eq; change (0:ℕ)=1 at h; omega)).1
    have hnon := universal_x_nonnegative (show k j≤k j+2 by omega)
      (fun i => (w j i)⁻¹) (fun i => inv_pos.mpr (hw j i))
    change lower j ≤ rho (fun i => (w j i)⁻¹) (k j)
    rw [rho,ExpansionPairs.inverse_pair_mean (w j) (hw j) (hs j),div_div_eq_mul_div]
    apply (le_div_iff₀ (by positivity)).2
    have id : lower j*((k j:ℝ)+1) = (min (P j) 4*(n j:ℝ))*(b j*c j) := by
      dsimp only [lower]; field_simp [show (k j:ℝ)+1≠0 by positivity]
    rw [id]
    exact mul_le_mul hx he (mul_nonneg (hb j).le (hw j 1).le) hnon
  have upper := inverse_equal_atoms_upper hk w hw hs
    (fun j => Fin.castLEEmb (show 2 ≤ k j+2 by omega)) h₀ h₁
  apply tendsto_order.2
  constructor
  · intro l hl
    filter_upwards [HE,(tendsto_order.1 hlow).1 l hl] with j h hj
    exact hj.trans_le h
  · intro u hu
    have hh := upper (u-2/3) (by linarith)
    simpa using hh

end VolumePaper.PairEnd

