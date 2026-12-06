import VolumePaper.DesignRankOne

namespace VolumePaper.Design
open VolumePaper.Model Matrix Finset
open scoped BigOperators
noncomputable section

/-- Finite probability law whose labeled support is isotropic. Repeated
labels for the same vector represent the sum of their probabilities. -/
structure Isotropic {m d : ℕ} (p : Fin m → ℝ) (V : RMat m d) : Prop where
  positive : ∀ i, 0 < p i
  mass : ∑ i, p i = 1
  moment : ∑ i, p i • vecMulVec (V i) (V i) = (1 : Square d)

theorem moment_gram {m d : ℕ} (p : Fin m → ℝ) (V : RMat m d) :
    (∑ i, p i • vecMulVec (V i) (V i)) = Vᵀ * diagonal p * V := by
  ext j k
  simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  rw [Matrix.mul_apply]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

theorem Isotropic.column_norm {m d : ℕ} {p : Fin m → ℝ} {V : RMat m d}
    (h : Isotropic p V) (j : Fin d) : ∑ i, p i * V i j ^ 2 = 1 := by
  have E := congrArg (fun A : Square d => A j j) h.moment
  simpa [Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,pow_two] using E

theorem Isotropic.map_orthogonal {m d : ℕ} {p : Fin m → ℝ} {V : RMat m d}
    (h : Isotropic p V) (O : Square d) (hO : Orthogonal O) :
    Isotropic p (V*O) := by
  refine ⟨h.positive,h.mass,?_⟩
  rw [moment_gram, transpose_mul]
  have H := h.moment
  rw [moment_gram] at H
  rw [Matrix.mul_assoc Oᵀ Vᵀ, Matrix.mul_assoc Oᵀ, ← Matrix.mul_assoc (Vᵀ * diagonal p),
    ← Matrix.mul_assoc Oᵀ, H, Matrix.mul_one]
  exact hO

private theorem weighted_quad {m d : ℕ} {p : Fin m → ℝ} {V : RMat m d}
    (h : Isotropic p V) (f : Fin d → ℝ) :
    ∑ i, p i * (∑ j, f j * V i j ^ 2) = ∑ j, f j := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp_rw [show ∀ i, p i * (f j * V i j^2) = f j * (p i * V i j^2) from fun i => by ring]
  rw [← mul_sum, h.column_norm j, mul_one]

private theorem select_update {m d : ℕ} {p : Fin m → ℝ} {V : RMat m d}
    (h : Isotropic p V) (y : Fin d → ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hmean : 1 ≤ (∑ j, y j^2)/Δ - ∑ j, y j) :
    ∃ i, Δ * (1 + ∑ j, y j * V i j^2) ≤ ∑ j, y j^2 * V i j^2 := by
  let s (i : Fin m) := (∑ j, y j^2*V i j^2)/Δ - ∑ j, y j*V i j^2
  have H : ∑ i, p i*s i = (∑ j, y j^2)/Δ - ∑ j, y j := by
    simp only [s,mul_sub,sum_sub_distrib,←mul_div_assoc,←sum_div]
    rw [weighted_quad h (fun j => y j^2), weighted_quad h y]
  have E : ∃ i, 1 ≤ s i := by
    by_contra! hn
    have hne : (univ : Finset (Fin m)).Nonempty := by
      by_contra hh
      have hempty := Finset.not_nonempty_iff_eq_empty.mp hh
      have Hmass := h.mass
      rw [hempty,sum_empty] at Hmass
      norm_num at Hmass
    have hl := sum_lt_sum_of_nonempty hne
      (fun i _ => mul_lt_mul_of_pos_left (hn i) (h.positive i))
    simp only [mul_one,H,h.mass] at hl
    exact (not_lt_of_ge hmean) hl
  obtain ⟨i,hi⟩ := E
  refine ⟨i,?_⟩
  have hi' : 1 + (∑ j, y j*V i j^2) ≤ (∑ j, y j^2*V i j^2)/Δ := by
    dsimp [s] at hi
    linarith
  rw [mul_comm]
  exact (le_div_iff₀ hΔ).mp hi'

theorem diagonal_barrier_step {m d : ℕ} (hd : 0 < d) {p : Fin m → ℝ} {V : RMat m d}
    (h : Isotropic p V) (a : Fin d → ℝ) (ha : ∀ j, 0<a j)
    {ε : ℝ} (hε : 0<ε) (htrace : ∑ j, (a j)⁻¹ ≤ ε) :
    let δ := (1+ε)⁻¹
    ∃ i, (diagonal (fun j => a j - δ) + vecMulVec (V i) (V i)).PosDef ∧
      ((diagonal (fun j => a j - δ) + vecMulVec (V i) (V i))⁻¹).trace ≤ ∑ j, (a j)⁻¹ := by
  let δ := (1+ε)⁻¹
  let x (j : Fin d) := (a j)⁻¹
  let y (j : Fin d) := (a j-δ)⁻¹
  have hp : 0<1+ε := by linarith
  have hδ : 0<δ := inv_pos.mpr hp
  have hδ' : 1/δ = 1+ε := by simp [δ]
  have hx (j) : 0<x j := inv_pos.mpr (ha j)
  have hδa (j) : δ<a j := by
    have hl := single_le_sum (f := x) (fun k _ => (hx k).le) (mem_univ j)
    have hxε : x j < 1+ε := by change ∑ k, x k ≤ ε at htrace; linarith [hl]
    have H := inv_lt_inv₀ hp (hx j)
    simpa [δ, x] using H.mpr hxε
  have hy (j) : 0<y j := inv_pos.mpr (sub_pos.mpr (hδa j))
  have he (j) : y j-x j = δ*(x j*y j) := by
    dsimp only [y,x]
    field_simp [(ha j).ne', (sub_pos.mpr (hδa j)).ne']
    <;> ring
  have hm : δ*(∑ j,x j)≤1 := by
    rw [mul_comm]
    change (∑ j, x j)*(1+ε)⁻¹ ≤ 1
    rw [←div_eq_mul_inv]
    exact (div_le_one hp).mpr (by linarith only [htrace])
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let Δ := (∑ j, y j) - ∑ j,x j
  have H := reciprocal_gap x y hδ hx hy he hm
  change 0<Δ ∧ 1/δ - (∑ j,x j) ≤ (∑ j,y j^2)/Δ - ∑ j,y j at H
  have hmean : 1 ≤ (∑ j,y j^2)/Δ - ∑ j,y j := by rw [hδ'] at H; linarith [H.2,htrace]
  obtain ⟨i,hi⟩ := select_update h y H.1 hmean
  have hpos : (diagonal (fun j => a j-δ)).PosDef :=
    Matrix.posDef_diagonal_iff.mpr (fun j => sub_pos.mpr (hδa j))
  refine ⟨i,hpos.add_posSemidef (rankOne_posSemidef (V i)),?_⟩
  have Hr := diagonal_rankOne_trace y (V i) hy
  have eq : (fun j => (y j)⁻¹) = fun j => a j-δ := by ext j; simp [y]
  rw [eq] at Hr
  change _ ≤ ∑ j,x j
  rw [Hr]
  have Hpos : 0 < 1 + ∑ j,y j*V i j^2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun j _ => mul_nonneg (hy j).le (sq_nonneg _))
  have hf := (le_div_iff₀ Hpos).2 hi
  change Δ ≤ _ at hf
  dsimp only [Δ] at hf
  linarith only [hf]

end
end VolumePaper.Design
