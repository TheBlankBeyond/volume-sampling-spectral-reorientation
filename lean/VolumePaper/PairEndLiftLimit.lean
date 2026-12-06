import VolumePaper.PairEndPhysicalLift
import VolumePaper.PairEndCounts

namespace VolumePaper.PairEnd
open Matrix Finset Filter VolumePaper.Model
open scoped BigOperators Topology

private def num (t p q di dj : ℝ) := 2*t*p*q+di*q+dj*p
private def den (t p q di dj c c' : ℝ) := t^2*p*q+t*di*q+t*dj*p+di*dj-c*c'

theorem finiteRepCost_scale (N t p q di dj c c' : ℝ) (hn : N≠0) :
    finiteRepCost t p q di dj c c'=N*finiteRepCost (N*t) (p/N) (q/N) di dj c c' := by
  dsimp [finiteRepCost]
  rw [mul_div_assoc']
  congr 1 <;> field_simp <;> ring

/-- Limiting positive slack controls every replicated pair, including pairs
whose limiting determinant is zero, without taking an inverse at a singular
limiting block. -/
theorem limiting_pair_lower (t p q di dj c c' : ℕ → ℝ) {P Q D F U V K : ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hp : Tendsto p atTop (𝓝 P)) (hq : Tendsto q atTop (𝓝 Q))
    (hd : Tendsto di atTop (𝓝 D)) (hf : Tendsto dj atTop (𝓝 F))
    (hu : Tendsto c atTop (𝓝 U)) (hv : Tendsto c' atTop (𝓝 V))
    (pos : ∀ᶠ j in atTop, 0<t j ∧ 0<p j ∧ 0<q j ∧ 0≤di j ∧ 0≤dj j ∧ c j*c' j≤di j*dj j)
    (hstrict : K*(D*F-U*V)<D*Q+F*P) :
    ∀ᶠ j in atTop, K<finiteRepCost (t j) (p j) (q j) (di j) (dj j) (c j) (c' j) := by
  have H₁ : Tendsto (fun j => num (t j) (p j) (q j) (di j) (dj j)) atTop (𝓝 (D*Q+F*P)) := by
    have h := ((((ht.const_mul 2).mul hp).mul hq).add (hd.mul hq)).add (hf.mul hp)
    simpa [num] using h
  have H₂ : Tendsto (fun j => den (t j) (p j) (q j) (di j) (dj j) (c j) (c' j)) atTop (𝓝 (D*F-U*V)) := by
    have h := ((((((ht.pow 2).mul hp).mul hq).add ((ht.mul hd).mul hq)).add
      ((ht.mul hf).mul hp)).add (hd.mul hf)).sub (hu.mul hv)
    simpa [den] using h
  filter_upwards [pos,((H₂.const_mul K).eventually_lt H₁ hstrict)] with j h hslack
  have hden : 0<den (t j) (p j) (q j) (di j) (dj j) (c j) (c' j) := by
    obtain ⟨ht,hp,hq,hd,hf,hg⟩ := h
    dsimp only [den]
    linarith only [show 0<(t j)^2*p j*q j by positivity,
      show 0≤t j*di j*q j by positivity,show 0≤t j*dj j*p j by positivity,hg]
  exact (lt_div_iff₀ hden).2 hslack

theorem weighted_covariance_psd {r d : ℕ} (U : RMat r d) (a : Fin d → ℝ) (ha : ∀k,0≤a k)
    (i j : Fin r) :
    let C := U*diagonal a*Uᵀ
    0≤C i i ∧ C i j*C j i≤C i i*C j j := by
  let C := U*diagonal a*Uᵀ
  have hC : C.PosSemidef := (posSemidef_diagonal_iff.mpr ha).mul_mul_conjTranspose_same U
  let e : Fin 2 → Fin r := ![i,j]
  have H := (hC.submatrix e).det_nonneg
  rw [Matrix.det_fin_two] at H
  change 0≤C i i*C j j-C i j*C j i at H
  exact ⟨hC.diag_nonneg,sub_nonneg.mp H⟩

end VolumePaper.PairEnd

