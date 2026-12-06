import VolumePaper.PairEndSortedPatterns
import VolumePaper.PairEndBlockLimits

namespace VolumePaper.PairEnd
open Matrix Finset Filter VolumePaper.Model
open scoped BigOperators Topology

/-- Limits of arbitrary positive normalized physical spectra force one of
the closed adverse patterns, for every prescribed primary fraction and
three-axis core orientation. -/
theorem sorted_limit_obstruction {k R D : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hn : ∀j,3+R j+D j=k j+2) (hD : ∀j,0<D j) (hDg : Tendsto D atTop atTop)
    (hshare : Tendsto (fun j => (D j:ℝ)/(k j+2:ℕ)) atTop (𝓝 1))
    (w : ∀j,Fin (k j+2) → ℝ) (hw : ∀j i,0<w j i) (hs : ∀j,∑i,w j i=1) (ho : ∀j,Antitone (w j))
    (A : Fin 3 → ℝ) {L e r p : ℝ} (he : 0<e) (hp : 0<p) (hp' : p<1)
    (hal : ∀i,Tendsto (fun j => leadingThree (w j) (by have := hn j; omega) i) atTop (𝓝 (A i)))
    (hδ : Tendsto (fun j => diffuseSlice (w j) (R j) (D j) (hn j) ⟨0,hD j⟩) atTop (𝓝 0))
    (hr : Tendsto (fun j => ∑i,diffuseSlice (w j) (R j) (D j) (hn j) i) atTop (𝓝 r))
    (hρ : Tendsto (fun j => rho (fun i => (w j i)⁻¹) (k j)) atTop (𝓝 L))
    (hem : Tendsto (fun j => elementary (w j) 2) atTop (𝓝 e)) (Q : Square 3) (hQ : Orthogonal Q) :
    let C := orientation A Q
    let u := p*r/3
    let V := p/3*((1-(∑i,A i)-p*r)/(1-p))
    ∃l z : Region,BadPair (L/(e*(p/3))) (regionDiag C (fun _ => u) V l)
      (regionDiag C (fun _ => u) V z) (regionOff C (fun _ => u) l z) := by
  let N j := k j+2
  let h j := primaryHalf p (D j)
  let B j := 2*h j+1
  let S j := N j-3*B j
  let a j := leadingThree (w j) (show 3≤k j+2 by have := hn j; omega)
  let C j := orientation (a j) Q
  let β j := diffuseSlice (w j) (R j) (D j) (hn j)
  let δ j := β j ⟨0,hD j⟩
  let y j := ((2*h j:ℕ):ℝ)/D j*(∑i,β j i)
  let T j := x (fun i => (w j i)⁻¹) (k j)/(B j:ℝ)
  let u := p*r/3
  have hK j : 3*(2*h j)≤D j := primary_half_fits hp.le hp'.le _
  have hNg : Tendsto N atTop atTop := tendsto_atTop_mono (fun j => show k j≤N j from by dsimp [N]; omega) hk
  obtain ⟨hK',hB⟩ := odd_group_count_limits hp.le D N hDg hNg hshare
  change Tendsto (fun j => (B j:ℝ)/N j) atTop (𝓝 (p/3)) at hB
  have hlarge : ∀ᶠ j in atTop,3*B j<N j := by
    have hi : 0<(1:ℝ)/3-p/3 := by linarith
    filter_upwards [(tendsto_order.1 hB).2 (1/3) (by linarith)] with j hj
    have hn' : 0<(N j:ℝ) := by dsimp [N]; positivity
    have hq := (div_lt_iff₀ hn').mp hj
    exact_mod_cast (show (3:ℝ)*B j<N j by linarith only [hq])
  let G j (m : Fin 3 → ℝ) (Z : ℝ) := (∀g,|m g-y j|≤3*δ j) ∧
    |Z-(1-(∑i,a j i)-3*y j)|≤6*δ j ∧
    ∃l z : Region,BadPair (T j) (regionDiag (C j) m ((B j:ℝ)*(Z/S j)) l)
      (regionDiag (C j) m ((B j:ℝ)*(Z/S j)) z) (regionOff (C j) m l z)
  have choose' (j : ℕ) : ∃m Z,3*B j<N j → G j m Z := by
    by_cases hj : 3*B j<N j
    · obtain ⟨m,Z,H⟩ := sorted_block_obstruction (hn j) (hD j) (hK j) hj (w j) (hw j) (hs j) (ho j) Q hQ
      exact ⟨m,Z,fun _ => H⟩
    · exact ⟨0,0,fun hz => (hj hz).elim⟩
  choose m Z HG using choose'
  have HG' : ∀ᶠ j in atTop,G j (m j) (Z j) := hlarge.mono (fun j h => HG j h)
  have hy : Tendsto y atTop (𝓝 u) := by
    have H := hK'.mul hr
    simpa only [y,u,h,div_mul_eq_mul_div] using H
  have hms g : Tendsto (fun j => m j g) atTop (𝓝 u) := by
    apply vanishing_discrepancy hy (show Tendsto (fun j => 3*δ j) atTop (𝓝 0) by simpa using hδ.const_mul 3)
    exact HG'.mono fun j hh => hh.1 g
  have ha := tendsto_finsetSum univ (fun i _ => hal i)
  have hz : Tendsto Z atTop (𝓝 (1-(∑i,A i)-p*r)) := by
    have hh := ((tendsto_const_nhds (x:=(1:ℝ))).sub ha).sub (hy.const_mul 3)
    rw [show 3*u=p*r by dsimp [u]; ring] at hh
    apply vanishing_discrepancy hh (show Tendsto (fun j => 6*δ j) atTop (𝓝 0) by simpa using hδ.const_mul 6)
    exact HG'.mono fun j h => h.2.1
  have hs' : Tendsto (fun j => (S j:ℝ)/N j) atTop (𝓝 (1-p)) := by
    have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub (hB.const_mul 3)
    rw [show 3*(p/3)=p by ring] at hh
    apply hh.congr'
    filter_upwards [hlarge] with j hj
    simp only [S,Nat.cast_sub hj.le,Nat.cast_mul,Nat.cast_ofNat]
    have hn' : (N j:ℝ)≠0 := by dsimp [N]; positivity
    field_simp
  have hV : Tendsto (fun j => (B j:ℝ)*(Z j/S j)) atTop (𝓝 (p/3*((1-(∑i,A i)-p*r)/(1-p)))) := by
    apply (hB.mul (hz.div hs' (sub_ne_zero.mpr hp'.ne'))).congr'
    filter_upwards [hlarge] with j hj
    have hn' : (N j:ℝ)≠0 := by dsimp [N]; positivity
    have hs'' : (S j:ℝ)≠0 := by exact_mod_cast (Nat.sub_pos_of_lt hj).ne'
    change ((B j:ℝ)/N j)*(Z j/((S j:ℝ)/N j))=(B j:ℝ)*(Z j/S j)
    field_simp
  exact pattern_limit C m _ T (orientation_limit a A hal Q) hms hV
    (cap_limit hk (fun j => show 0<B j by dsimp [B]; omega) w hw hs he (by positivity) hρ hem hB)
    (HG'.mono (fun j h => h.2.2))

end VolumePaper.PairEnd
