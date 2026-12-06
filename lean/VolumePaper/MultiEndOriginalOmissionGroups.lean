import VolumePaper.MultiEndOmissionGeneralRank
import VolumePaper.MultiEndStrongLabels
import VolumePaper.MultiEndSharpOmissionScaling

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators ENNReal

/-- The finite physical estimate in the original ordering and game units.
The proof chooses a real orientation, a physical minimizing set and all
balanced group populations internally. -/
theorem original_spectrum_omission_bound (k m N L : ℕ) (hm : 0<m) (np : 0<N)
    (v : Fin (k+m)→ℝ) (vp : ∀i,0<v i) (norm : elementary v (k+1)=elementary v k)
    (P : Finset (Fin (k+m))) (room : L≤P.card) (lp : 0<L) (fit : P.card≤N)
    (popfit : N≤k+m) (omitfit : m≤P.card)
    (e : Fin P.card ↪ Fin N) {a c D₀ D u h M δ S : ℝ} (ap : 0<a) (cn : 0≤c)
    (dp : 0<D₀) (more : D₀≤D) (up : 0<u) (hp : 0<h) (mp : 0<M) (del : 0<δ) (ds : δ<1)
    (sp : 0<S) (weak : ∀i∉P,(v i)⁻¹≤c)
    (pop : a≤(N:ℝ)*(((k+m)/N:ℕ):ℝ)) (noise : c*((N:ℝ)*(((k+m+N-1)/N:ℕ):ℝ))≤D₀)
    (cap : D*M≤u)
    (mass : 0<∑i∈P,min (v i) M) (rank : (L:ℝ)*u⁻¹≤(δ/2)*(h*sqrt P.card))
    (raw : haarFrame N P.card e (someHaarMinor (q:=P.card) u (h*sqrt P.card))<1)
    (entropy : (2:ℝ≥0∞)^N*((P.card.choose L:ℝ≥0∞)*
      ENNReal.ofReal (exp (-(δ^2/(128*M))*((L:ℝ)*∑i∈P,min (v i) M))))<ENNReal.ofReal (δ/4)) :
    (a/((k:ℝ)+1))/(1+D₀/D)*
      (((1-δ)*((∑i∈P,min (v i) M)/S)*h)*(sqrt (m:ℝ)/sqrt P.card)-
        sqrt (m:ℝ)*((P.card:ℝ)-m)/(D*S))≤sqrt (m:ℝ)*rho v k/S := by
  classical
  have size : P.card+Pᶜ.card=k+m := by simp
  have rp : 0<(P.card:ℝ) := by exact_mod_cast lp.trans_le room
  obtain ⟨z,w,zp,game,wp,wc,strong,weak₂,total⟩ := strong_labels_game (k:=k) v vp (by omega) P M mp weak
  obtain ⟨q,⟨g⟩,qp,pops⟩ := balanced_populations np (show N≤P.card+Pᶜ.card by omega)
  have n₀ : P.card+Pᶜ.card-k=m := by omega
  have pop' (i) : a≤(N:ℝ)*q i := pop.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast (show (k+m)/N≤q i by simpa [size] using (pops i).1)) (Nat.cast_nonneg _))
  have noise' (i) : c*((N:ℝ)*q i)≤D₀ := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (by exact_mod_cast (show q i≤(k+m+N-1)/N by simpa [size] using (pops i).2))
      (Nat.cast_nonneg _)) cn).trans noise
  have main := prescribed_omission_rank_lower N P.card L Pᶜ.card k room lp np e fit (by omega)
    (by omega) z zp w wp q qp g ap cn dp more up (mul_pos hp (sqrt_pos.mpr rp)) mp del ds strong weak₂
    pop' noise' (fun i=>(mul_le_mul_of_nonneg_left (wc i) (dp.trans_le more).le).trans cap) wc
    (total.symm ▸ mass) rank raw (total.symm ▸ entropy)
  dsimp only at main
  rw [n₀,total,game] at main
  exact sharp_omission_scaling v vp hm norm (dp.trans_le more) dp.le sp rp main

#print axioms original_spectrum_omission_bound
end VolumePaper.MultiEnd
