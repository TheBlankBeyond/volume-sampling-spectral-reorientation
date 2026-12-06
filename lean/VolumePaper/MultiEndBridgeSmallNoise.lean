import VolumePaper.MultiEndDirectBridgeRotation

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators ENNReal

/-- Uniform bridge estimate including vanishing total bridge mass. -/
theorem direct_small_bridge {ι : Type*} [Fintype ι] {N r b L q₀ : ℕ} (np : 0<N)
    (lp : 0<L) (fit : L≤b) (α : (Fin r⊕Fin b)≃Fin N) (O : Square N) (ort : Orthogonal O)
    (U : RMat N r) (W : RMat N b) (head : ∀i j,O i (α (.inl j))=U i j)
    (bridge : ∀i j,O i (α (.inr j))=W i j) (q : ι→ℕ) (f : ∀j,Fin (q j) ↪ Fin N)
    (room : ∀j,q₀≤q j) (w : Fin b→ℝ) {u H c δ τ : ℝ} (up : 0<u) (cp : 0<c)
    (dp : 0<δ) (ds : δ<1) (tp : 0<τ) (hn : 1≤H)
    (wn : ∀i,0≤w i) (wc : ∀i,w i≤c)
    (raw : U∉someHaarMinor (q:=q₀) u H) (rank : (L:ℝ)*u⁻¹≤(δ/2)*(H-1))
    (budget : (Fintype.card ι:ℝ≥0∞)*((N.choose L : ℝ≥0∞)*
      ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*τ))))<ENNReal.ofReal (δ/4)) :
    ∃Z : RealOrthogonal b,∀j,
      let R := U.submatrix (f j) id
      let C := W.submatrix (f j) id
      let A := ((N:ℝ) • (R*Rᵀ)+u • (1 : Square (q j)))⁻¹
      ((1-δ)*((∑i,w i)-τ)/b)*(H-1)≤weightedGram w (Z.valᵀ*(Cᵀ*A*C)*Z.val) := by
  classical
  by_cases has : τ≤∑i,w i
  · have bn : b≤N := by
      have h := Fintype.card_congr α
      simp only [Fintype.card_sum,Fintype.card_fin] at h
      omega
    have limit : (b.choose L : ℝ≥0∞)*ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*∑i,w i)))≤
        (N.choose L:ℝ≥0∞)*ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*τ))) := by
      apply mul_le_mul' (by exact_mod_cast Nat.choose_le_choose L bn)
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (mul_le_mul_of_nonneg_left has (Nat.cast_nonneg _)) (neg_nonpos.mpr (div_nonneg (sq_nonneg δ) (by positivity)))))
    obtain ⟨Z,safe⟩ := direct_bridge_rotation np lp fit α O ort U W head bridge q f room w up cp dp ds
      wn wc (tp.trans_le has) raw rank ((mul_le_mul_left' limit _).trans_lt budget)
    refine ⟨Z,fun j=>?_⟩
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_self _ tp.le) (sub_pos.mpr ds).le) (Nat.cast_nonneg _)) (sub_nonneg.mpr hn)).trans (safe j).le
  · refine ⟨1,fun j=>?_⟩
    let R := U.submatrix (f j) id
    let C := W.submatrix (f j) id
    let A := ((N:ℝ) • (R*Rᵀ)+u • (1 : Square (q j)))⁻¹
    have ps : A.PosSemidef := (inverse_positive_ridge_eigen_cap _ ((posSemidef_self_mul_conjTranspose R).smul
      (Nat.cast_nonneg N : 0≤(N:ℝ))) up).choose
    have bs : (Cᵀ*A*C).PosSemidef := ps.conjTranspose_mul_mul_same C
    have pp : 0≤weightedGram w (Cᵀ*A*C) := sum_nonneg (fun i _=>mul_nonneg (wn i) (bs.diag_nonneg (i:=i)))
    have low := mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ds).le (sub_nonpos.mpr (le_of_not_ge has))) (Nat.cast_nonneg b : 0≤(b:ℝ)))
      (sub_nonneg.mpr hn)
    simpa using low.trans pp

#print axioms direct_small_bridge
end VolumePaper.MultiEnd
