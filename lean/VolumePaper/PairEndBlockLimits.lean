import VolumePaper.PairEndBlockCounts
import VolumePaper.PairEndPatternLimit

namespace VolumePaper.PairEnd
open Finset Matrix Filter VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Topology

theorem cap_limit {k B : ℕ → ℕ} (hk : Tendsto k atTop atTop) (hB : ∀j,0<B j)
    (w : ∀j,Fin (k j+2) → ℝ) (hw : ∀j i,0<w j i) (hs : ∀j,∑i,w j i=1)
    {L e b : ℝ} (he : 0<e) (hb : 0<b)
    (hρ : Tendsto (fun j => rho (fun i => (w j i)⁻¹) (k j)) atTop (𝓝 L))
    (hem : Tendsto (fun j => elementary (w j) 2) atTop (𝓝 e))
    (hbs : Tendsto (fun j => (B j:ℝ)/(k j+2:ℕ)) atTop (𝓝 b)) :
    Tendsto (fun j => x (fun i => (w j i)⁻¹) (k j)/(B j:ℝ)) atTop (𝓝 (L/(e*b))) := by
  have hn : Tendsto (fun j => ((k j+2:ℕ):ℝ)) atTop atTop := by
    simpa using (tendsto_natCast_atTop_atTop.comp hk).atTop_add (tendsto_const_nhds (x:=(2:ℝ)))
  have hsize : Tendsto (fun j => ((k j:ℝ)+1)/(k j+2:ℕ)) atTop (𝓝 1) := by
    have H := (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hn)
    rw [sub_zero] at H
    apply H.congr
    intro j; push_cast; field_simp; ring
  have H := (hρ.mul hsize).div (hem.mul hbs) (mul_ne_zero he.ne' hb.ne')
  rw [mul_one] at H
  apply H.congr
  intro j
  have hE := universal_elementary_positive (show 2≤k j+2 by omega) (w j) (hw j)
  have hβ : (B j:ℝ)≠0 := by exact_mod_cast (hB j).ne'
  change (rho (fun i => (w j i)⁻¹) (k j)*(((k j:ℝ)+1)/(k j+2:ℕ)))/
    (elementary (w j) 2*((B j:ℝ)/(k j+2:ℕ)))=_
  simp only [rho,ExpansionPairs.inverse_pair_mean (w j) (hw j) (hs j)]
  push_cast
  field_simp

theorem orientation_limit (a : ℕ → Fin 3 → ℝ) (A : Fin 3 → ℝ)
    (ha : ∀i,Tendsto (fun j => a j i) atTop (𝓝 (A i))) (Q : Square 3) (g k : Fin 3) :
    Tendsto (fun j => orientation (a j) Q g k) atTop (𝓝 (orientation A Q g k)) := by
  simp only [pairtail_orient_entry]
  exact tendsto_finsetSum _ (fun i _ => ((ha i).const_mul _).mul_const _)

theorem orientation_window (A : Fin 3 → ℝ) {a : ℝ} (hA : ∀i,0≤A i ∧ A i≤a)
    (Q : Square 3) (hQ : Orthogonal Q) (i : Fin 3) : 0≤orientation A Q i i ∧ orientation A Q i i≤a := by
  have h := congrArg (fun M : Square 3 => M i i) (show Q*Qᵀ=1 from mul_eq_one_comm.mp hQ)
  change (Q*Qᵀ) i i=(1 : Square 3) i i at h
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply_eq,←sq] at h
  simp only [pairtail_orient_entry]
  have eq (u : Fin 3) : Q i u*A u*Q i u=A u*(Q i u)^2 := by ring
  simp only [eq]
  refine ⟨sum_nonneg (fun k _ => mul_nonneg (hA k).1 (sq_nonneg _)),?_⟩
  calc
    _ ≤ ∑k,a*(Q i k)^2 := sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right (hA k).2 (sq_nonneg _))
    _ = a := by rw [←mul_sum,h,mul_one]

theorem vanishing_discrepancy {x y err : ℕ → ℝ} {b : ℝ} (h : Tendsto y atTop (𝓝 b))
    (h₀ : Tendsto err atTop (𝓝 0)) (H : ∀ᶠ j in atTop, |x j-y j|≤err j) : Tendsto x atTop (𝓝 b) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun j => y j-err j) atTop (𝓝 b) by simpa using h.sub h₀)
    (show Tendsto (fun j => y j+err j) atTop (𝓝 b) by simpa using h.add h₀)
  · exact H.mono (fun _ q => by linarith only [(abs_le.mp q).1])
  · exact H.mono (fun _ q => by linarith only [(abs_le.mp q).2])

end VolumePaper.PairEnd
