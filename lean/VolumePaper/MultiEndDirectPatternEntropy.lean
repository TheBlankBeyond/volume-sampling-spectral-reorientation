import VolumePaper.MultiEndPairingEntropy

namespace VolumePaper.MultiEnd
open Real Filter Finset
open scoped Topology ENNReal BigOperators

/-- One fixed number of Haar directions pays for every row/subtype pattern
in an exponential family with a common lower effective-rank fraction. -/
theorem direct_pattern_entropy {N : ℕ→ℕ} (grow : Tendsto N atTop atTop) (K : ℕ)
    {β δ : ℝ} (bp : 0<β) (dp : 0<δ) :
    ∃L : ℕ,0<L ∧ ∀ᶠn in atTop,∀(ι : Type) [Fintype ι] (q : ι→ℕ) (T : ι→ℝ) (c : ℝ),
      0<c → Fintype.card ι≤2^(K*N n) → (∀j,q j≤N n) → (∀j,β*(N n:ℝ)≤T j/c) →
      (∑j,(Nat.choose (q j) L:ℝ≥0∞)*ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*T j))))
        <ENNReal.ofReal (δ/8) := by
  have cnt : ∀ᶠn in atTop,((K*N n:ℕ):ℝ)≤(K:ℝ)*N n := Eventually.of_forall (fun n=>by simp)
  have m : ∀ᶠn in atTop,β*(N n:ℝ)≤(β*(N n:ℝ))/1 := Eventually.of_forall (fun n=>by simp)
  obtain ⟨L,lp,rate⟩ := pairing_entropy_eventually grow bp (show 0<δ/2 by positivity) cnt
    (Eventually.of_forall (fun _=>zero_lt_one)) m
  refine ⟨L,lp,?_⟩
  filter_upwards [rate] with n h
  intro ι fi q T c cp cardinal dims thick
  let B := ((N n).choose L:ℝ≥0∞)*ENNReal.ofReal (exp (-((δ/2)^2/(128*1))*((L:ℝ)*(β*(N n:ℝ)))))
  have bound (j) : (Nat.choose (q j) L:ℝ≥0∞)*ENNReal.ofReal (exp (-(δ^2/(128*c))*((L:ℝ)*T j)))≤B := by
    apply mul_le_mul' (by exact_mod_cast Nat.choose_le_choose L (dims j)) (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
    have amount : (δ/2)^2*(L:ℝ)/128≤δ^2*(L:ℝ)/128 := by
      have hh : 0≤δ^2*(L:ℝ) := by positivity
      nlinarith only [hh]
    have cmp := mul_le_mul amount (thick j) (mul_nonneg bp.le (Nat.cast_nonneg _)) (by positivity)
    calc _ = -(δ^2*(L:ℝ)/128*(T j/c)) := by field_simp
         _ ≤ -((δ/2)^2*(L:ℝ)/128*(β*N n)) := neg_le_neg cmp
         _ = _ := by ring
  calc _ ≤ ∑_j : ι,B := sum_le_sum (fun j _=>bound j)
       _ = (Fintype.card ι:ℝ≥0∞)*B := by simp
       _ ≤ (2:ℝ≥0∞)^(K*N n)*B := mul_le_mul_right' (by exact_mod_cast cardinal) _
       _ < ENNReal.ofReal (δ/8) := by
         have eq : δ/2/4=δ/8 := by ring
         simpa only [B,eq] using h.2

#print axioms direct_pattern_entropy
end VolumePaper.MultiEnd
