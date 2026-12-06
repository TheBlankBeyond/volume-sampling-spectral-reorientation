import VolumePaper.PairEndTwoRowPhysical
import VolumePaper.PairEndProtector
import Mathlib.Tactic.FunProp

namespace VolumePaper.PairEnd
open Matrix Finset Filter VolumePaper.Model
open scoped BigOperators Topology
noncomputable section

def pairQuotient {n : ℕ} (O : Square n) (i j : Fin n) (w : Fin n→ℝ) : ℝ :=
  let T := ∑q,w q
  let f := fun a b => w a*w b*pairWeight (O i) (O j) a b
  (∑a,∑b,f a b*(T-w a-w b))/(∑a,∑b,f a b)

theorem physical_residual_spectral_monotone {n : ℕ} (v w : Fin n→ℝ)
    (vp : ∀ i,0<v i) (wp : ∀ i,0<w i) (le : ∀ i,v i≤w i)
    (O : Square n) (ho : Orthogonal O) (I : Finset (Fin n)) :
    residual (orientation v O) I≤residual (orientation w O) I := by
  have H := spectral_cap_residual (fun i => (w i)⁻¹) (fun i => (v i)⁻¹)
    (fun i => inv_pos.mpr (wp i)) (fun i => inv_pos.mpr (vp i))
    (one_pos : (0:ℝ)<1)
    (fun i => by simpa only [one_mul] using inv_anti₀ (vp i) (le i)) O ho Iᶜ
  unfold Model.residual
  rw [inverse_orientation O ho v (fun i => (vp i).ne'),
    inverse_orientation O ho w (fun i => (wp i).ne')]
  simpa only [inv_one,one_mul] using H

/-- An interval corner may have zero eigenvalues, provided the actual
two-row polynomial denominator is positive. It still certifies the
residual at every strictly positive ordered comparison point. -/
theorem pair_residual_lower_corner {n : ℕ} (O : Square n) (ho : Orthogonal O)
    {i j : Fin n} (ne : i≠j) (v w : Fin n→ℝ) (v0 : ∀i,0≤v i) (wp : ∀i,0<w i)
    (le : ∀ i,v i≤w i)
    (den : 0<∑a,∑b,v a*v b*pairWeight (O i) (O j) a b) :
    pairQuotient O i j v≤residual (orientation w O) {i,j} := by
  let f (s : ℝ) (a : Fin n) := v a+s*(w a-v a)
  have f0 : f 0=v := by funext a; simp [f]
  have lim : Tendsto (fun s => pairQuotient O i j (f s)) (𝓝[>] (0:ℝ))
      (𝓝 (pairQuotient O i j v)) := by
    have c : ContinuousAt (fun s => pairQuotient O i j (f s)) 0 := by
      unfold pairQuotient
      dsimp only
      apply ContinuousAt.div (by unfold f; fun_prop) (by unfold f; fun_prop)
      rw [f0]
      exact den.ne'
    exact f0 ▸ tendsto_nhdsWithin_of_tendsto_nhds c.tendsto
  have e : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ),s∈Set.Ioo 0 1 := by
    exact eventually_nhdsWithin_iff.mpr (by
      filter_upwards [eventually_lt_nhds (show (0:ℝ)<1 by norm_num)] with s hs sp
      exact ⟨sp,hs⟩)
  apply le_of_tendsto lim
  filter_upwards [e] with s hs
  have p a : 0<f s a := by
    have E := mul_pos hs.1 (wp a)
    have F := mul_nonneg (sub_nonneg.mpr hs.2.le) (v0 a)
    dsimp [f]
    nlinarith only [E,F]
  have f_le a : f s a≤w a := by
    dsimp [f]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs.2.le) (sub_nonneg.mpr (le a))]
  rw [show pairQuotient O i j (f s)=Model.residual (orientation (f s) O) {i,j} from
    (physical_pair_weighted_residual (f s) p O ho ne).symm]
  exact physical_residual_spectral_monotone (f s) w p wp f_le O ho {i,j}

#print axioms pair_residual_lower_corner
end
end VolumePaper.PairEnd
