import VolumePaper.MultiEndDirectSimultaneousRows
import VolumePaper.MultiEndDirectBridgeRotation

namespace VolumePaper.MultiEnd
open Matrix Finset Real MeasureTheory VolumePaper.Model
open scoped BigOperators ENNReal

theorem direct_row_score_nonneg {N r q : ℕ} (u : ℝ) (up : 0<u) (X : RMat r q)
    (w : Fin q→ℝ) (wn : ∀i,0≤w i) : 0≤weightedGram w (directRowResolvent N u X) := by
  have ps := (inverse_positive_ridge_eigen_cap ((N:ℝ) • (Xᵀ*X))
    ((posSemidef_conjTranspose_mul_self X).smul (Nat.cast_nonneg N)) up).choose
  exact sum_nonneg (fun i _=>mul_nonneg (wn i) (ps.diag_nonneg (i:=i)))

/-- Protect the physical covariances above a mass threshold and pay at most
that threshold on every other pattern. The bound covers zero and singular
conditional noise without an effective-rank assumption on the input. -/
theorem direct_small_noise_menu {ι : Type} [Fintype ι] {N r q₀ L : ℕ} (np : 0<N)
    (e : Fin r ↪ Fin N) (q : ι→ℕ) (f : ∀j,Fin (q j) ↪ Fin N) (O : ∀j,RealOrthogonal (q j))
    (w : ∀j,Fin (q j)→ℝ) (lp : 0<L) (fit : ∀j,L≤q j) (room : ∀j,q₀≤q j)
    {u c δ H τ : ℝ} (up : 0<u) (cp : 0<c) (dp : 0<δ) (ds : δ<1) (hn : 0≤H) (tp : 0<τ)
    (wn : ∀j i,0≤w j i) (wc : ∀j i,w j i≤c) (rank : (L:ℝ)*u⁻¹≤(δ/2)*H)
    (budget : ENNReal.ofReal (δ/4)*haarFrame N r e (someHaarMinor (q:=q₀) u H)+
      (Fintype.card ι:ℝ≥0∞)*((N.choose L:ℝ≥0∞)*ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*τ))))
      <ENNReal.ofReal (δ/4)) :
    ∃U : RMat N r,Parseval U ∧ U∉someHaarMinor (q:=q₀) u H ∧
      ∀j, ((1-δ)*((∑i,w j i)-τ)/(q j:ℝ))*H ≤
        weightedGram (w j) (directRowResolvent N u ((U.submatrix (f j) id)ᵀ*(O j).val)) := by
  classical
  let S := {j : ι // τ≤∑i,w j i}
  let Z := (N.choose L:ℝ≥0∞)*ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*τ)))
  have thick (j : S) : 0<∑i,w j.val i := tp.trans_le j.property
  have each (j : S) : (Nat.choose (q j.val) L:ℝ≥0∞)*ENNReal.ofReal (exp (-(δ^2/(128*c))*
      ((L:ℝ)*∑i,w j.val i)))≤Z := by
    have qn : q j.val≤N := by simpa using Fintype.card_le_of_injective _ (f j.val).injective
    apply mul_le_mul' (by exact_mod_cast Nat.choose_le_choose L qn)
    apply ENNReal.ofReal_le_ofReal
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left j.property (Nat.cast_nonneg _))
      (neg_nonpos.mpr (div_nonneg (sq_nonneg δ) (by positivity)))
  have price : (∑j : S,(Nat.choose (q j.val) L:ℝ≥0∞)*ENNReal.ofReal (exp (-(δ^2/(128*c))*
      ((L:ℝ)*∑i,w j.val i)))) ≤ (Fintype.card ι:ℝ≥0∞)*Z := by
    calc _ ≤ ∑_j : S,Z := sum_le_sum (fun j _=>each j)
         _ = (Fintype.card S:ℝ≥0∞)*Z := by simp
         _ ≤ _ := mul_le_mul_left (by exact_mod_cast Fintype.card_le_of_injective (Subtype.val : S→ι) Subtype.val_injective) _
  obtain ⟨U,pu,raw,good⟩ := direct_simultaneous_rows np e (fun j : S=>q j.val) (fun j=>f j.val)
    (fun j=>O j.val) (fun j=>w j.val) lp (fun j=>fit j.val) (fun j=>room j.val) up cp dp ds
    (fun j=>wn j.val) (fun j=>wc j.val) thick rank ((add_le_add le_rfl price).trans_lt budget)
  refine ⟨U,pu,raw,?_⟩
  intro j
  by_cases has : τ≤∑i,w j i
  · exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_self _ tp.le) (sub_pos.mpr ds).le) (Nat.cast_nonneg _)) hn).trans (good ⟨j,has⟩).le
  · have fail := sub_nonpos.mpr (le_of_not_ge has)
    exact (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ds).le fail) (Nat.cast_nonneg _)) hn).trans
      (direct_row_score_nonneg _ up _ _ (wn j))

#print axioms direct_small_noise_menu
end VolumePaper.MultiEnd
