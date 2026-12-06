import VolumePaper.MultiEndHaarTracePairing

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators ENNReal

/-- Relative lower-tail inequality with explicit constants for an actual
rotated anisotropic trace. Choosing fixed L as large as needed gives an
arbitrarily large exponential rate when the w spectrum has linear
effective rank and the a spectrum has diverging effective rank. -/
theorem haar_anisotropic_pairing_lower (s L : ℕ) (lp : 0<L) (a w : Fin (s+L)→ℝ)
    {M m δ : ℝ} (mp : 0<m) (Mp : 0<M) (dp : 0<δ) (ds : δ<1)
    (an : ∀i,0≤a i) (wn : ∀i,0≤w i) (ac : ∀i,a i≤m) (wc : ∀i,w i≤M)
    (mass : 0<∑i,w i) (rank : (L:ℝ)*m≤(δ/2)*(∑i,a i)) :
    let N := s+L
    ENNReal.ofReal (δ/4)*orthogonalHaar N
      {O | pairedTrace a w O≤((1-δ)*(∑i,w i)/N)*(∑i,a i)} ≤
      (N.choose L : ℝ≥0∞)*ENNReal.ofReal (exp (-(δ^2/(128*M))*((L:ℝ)*∑i,w i))) := by
  let N := s+L
  let T := ∑i,w i
  let A := ∑i,a i
  let b := (1-δ/2)*T/N
  let z := (1-δ)*T/N
  let H := (1-δ/4)*((L:ℝ)*T)
  have lpos : 0<(L:ℝ) := by exact_mod_cast lp
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by dsimp [N]; omega)
  have u₁ : 0<1-δ/2 := by linarith
  have u₂ : 0<1-δ/4 := by linarith
  have tp : 0<T := mass
  have bp : 0<b := div_pos (mul_pos u₁ tp) np
  have hp : 0<H := mul_pos u₂ (mul_pos lpos tp)
  have sz : b*((L:ℝ)*m)≤(b-z)*A := by
    have H₁ : (1-δ/2)*((L:ℝ)*m)≤(L:ℝ)*m := by
      simpa using mul_le_mul_of_nonneg_right (show 1-δ/2≤1 by linarith) (mul_pos lpos mp).le
    have H₂ := mul_le_mul_of_nonneg_left (H₁.trans rank) (div_pos tp np).le
    dsimp only [b,z,A]
    convert H₂ using 1 <;> ring
  have pbound : δ/4≤1-((N:ℝ)*((L:ℝ)*b))/H := by
    have eq : (N:ℝ)*((L:ℝ)*b)/H=(1-δ/2)/(1-δ/4) := by
      dsimp only [b,H]; field_simp
    rw [eq,le_sub_comm,div_le_iff₀ u₂]
    nlinarith only [sq_nonneg δ]
  have block := haar_trace_pairing_block_bound s L a w an wn mp bp hp ac sz
  have raw := weighted_gaussian_block_lower N L w Mp (show 0<δ/4 by positivity) wn wc
  have prob := ENNReal.ofReal_le_ofReal raw
  rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at prob
  change ENNReal.ofReal (δ/4)*orthogonalHaar N {O | pairedTrace a w O≤z*A}≤_
  apply ((mul_le_mul_right' (ENNReal.ofReal_le_ofReal pbound) _).trans block).trans
  apply mul_le_mul_left' _ _
  convert prob using 1
  congr 3
  ring

#print axioms haar_anisotropic_pairing_lower
end VolumePaper.MultiEnd
