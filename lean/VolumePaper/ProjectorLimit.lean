import VolumePaper.FrameModel
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace VolumePaper.ProjectorLimit
open VolumePaper.Model Matrix Finset Filter Set
open scoped Topology BigOperators
noncomputable section

/-- The trace of a regularized Gram block is the sum of its scalar resolvents. -/
theorem trace_resolvent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (h : A.IsHermitian) (t : ℝ)
    (hne : ∀ i, t + h.eigenvalues i ≠ 0) :
    (t • (1 : Matrix ι ι ℝ) + A)⁻¹.trace = ∑ i, (t + h.eigenvalues i)⁻¹ := by
  let φ := Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary
  let v := fun i => t + h.eigenvalues i
  have hdiag : A = φ (diagonal h.eigenvalues) := by
    simpa [φ, Function.comp_def] using h.spectral_theorem
  have hshift : t • (1 : Matrix ι ι ℝ) + A = φ (diagonal v) := by
    have hd : diagonal v = t • (1 : Matrix ι ι ℝ) + diagonal h.eigenvalues := by
      ext i j
      by_cases hij : i = j <;> simp [hij, v]
    rw [hd, map_add, map_smul, map_one, ← hdiag]
  have hmul : diagonal v * diagonal (fun i => (v i)⁻¹) = (1 : Matrix ι ι ℝ) := by
    rw [diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j <;> simp [one_apply, hij, v, hne]
  have hinv : (φ (diagonal v))⁻¹ = φ (diagonal fun i => (v i)⁻¹) :=
    Matrix.inv_eq_right_inv (by rw [← map_mul, hmul, map_one])
  rw [hshift, hinv]
  change ((h.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal (fun i => (v i)⁻¹) * (star (h.eigenvectorUnitary : Matrix ι ι ℝ))).trace = _
  rw [trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, trace_diagonal]

theorem gram_posSemidef {n d : ℕ} (U : RMat n d) (J : Finset (Fin n)) :
    (gram U J).PosSemidef := by
  simpa [gram] using Matrix.posSemidef_self_mul_conjTranspose (rows U J)

def ridgeCost {n d : ℕ} (U : RMat n d) (J : Finset (Fin n)) (t : ℝ) : ℝ :=
  (t • (1 : Matrix J J ℝ) + gram U J)⁻¹.trace

theorem ridgeCost_eq {n d : ℕ} (U : RMat n d) (J : Finset (Fin n)) {t : ℝ} (ht : 0 < t) :
    ridgeCost U J t = ∑ i, (t + (gram_posSemidef U J).1.eigenvalues i)⁻¹ :=
  trace_resolvent _ t fun i => ne_of_gt (add_pos_of_pos_of_nonneg ht ((gram_posSemidef U J).eigenvalues_nonneg i))

theorem det_iff_eigs {n d : ℕ} (U : RMat n d) (J : Finset (Fin n)) :
    (gram U J).det ≠ 0 ↔ ∀ i, (gram_posSemidef U J).1.eigenvalues i ≠ 0 := by
  rw [(gram_posSemidef U J).1.det_eq_prod_eigenvalues, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, RCLike.ofReal_real_eq_id, id_eq]

theorem inverseTrace_eq {n d : ℕ} (U : RMat n d) (J : Finset (Fin n))
    (hJ : (gram U J).det ≠ 0) :
    (gram U J)⁻¹.trace = ∑ i, ((gram_posSemidef U J).1.eigenvalues i)⁻¹ := by
  simpa using trace_resolvent (gram_posSemidef U J).1 0 (by simpa using (det_iff_eigs U J).mp hJ)

theorem ridgeCost_le_inverseTrace {n d : ℕ} (U : RMat n d) (J : Finset (Fin n))
    (hJ : (gram U J).det ≠ 0) {t : ℝ} (ht : 0 < t) :
    ridgeCost U J t ≤ (gram U J)⁻¹.trace := by
  rw [ridgeCost_eq U J ht, inverseTrace_eq U J hJ]
  apply sum_le_sum
  intro i _
  have hi := lt_of_le_of_ne ((gram_posSemidef U J).eigenvalues_nonneg i)
    (Ne.symm ((det_iff_eigs U J).mp hJ i))
  exact inv_anti₀ hi (le_add_of_nonneg_left ht.le)

/-- At a nonsingular row basis, the resolvent trace converges to the physical inverse trace. -/
theorem ridgeCost_tendsto {n d : ℕ} (U : RMat n d) (J : Finset (Fin n))
    (hJ : (gram U J).det ≠ 0) :
    Tendsto (ridgeCost U J) (𝓝[>] 0) (𝓝 (gram U J)⁻¹.trace) := by
  rw [inverseTrace_eq U J hJ]
  apply Tendsto.congr' (f₁ := fun t => ∑ i, (t + (gram_posSemidef U J).1.eigenvalues i)⁻¹)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ridgeCost_eq U J ht).symm
  apply tendsto_finsetSum
  intro i _
  have hlim : Tendsto (fun t : ℝ => t + (gram_posSemidef U J).1.eigenvalues i)
      (𝓝[>] 0) (𝓝 (0 + (gram_posSemidef U J).1.eigenvalues i)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.add tendsto_const_nhds)
  simpa using hlim.inv₀ (by simpa using (det_iff_eigs U J).mp hJ i)

/-- At a singular row block, at least one eigenvalue contributes exactly the pole 1/t. -/
theorem ridgeCost_tendsto_atTop {n d : ℕ} (U : RMat n d) (J : Finset (Fin n))
    (hJ : (gram U J).det = 0) :
    Tendsto (ridgeCost U J) (𝓝[>] 0) atTop := by
  classical
  have hh := mt (det_iff_eigs U J).mpr (not_ne_iff.mpr hJ)
  push Not at hh
  obtain ⟨i, hi⟩ := hh
  apply tendsto_atTop_mono' _ _ tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [ridgeCost_eq U J ht']
  have hb := single_le_sum (s := (univ : Finset J))
    (f := fun j => (t + (gram_posSemidef U J).1.eigenvalues j)⁻¹)
    (fun j _ => inv_nonneg.mpr (add_nonneg ht'.le ((gram_posSemidef U J).eigenvalues_nonneg j)))
    (mem_univ i)
  simpa [hi] using hb

def costSet {n : ℕ} (d : ℕ) (p : Finset (Fin n) → Prop)
    (f : Finset (Fin n) → ℝ) : Set ℝ :=
  {x | ∃ J : Finset (Fin n), J.card = d ∧ p J ∧ x = f J}

private theorem costSet_finite {n d : ℕ} (p : Finset (Fin n) → Prop)
    (f : Finset (Fin n) → ℝ) : (costSet d p f).Finite :=
  (Set.finite_range f).subset fun _ ⟨J, _, _, h⟩ => ⟨J, h.symm⟩

def hasBasis {n d : ℕ} (U : RMat n d) : Prop :=
  ∃ J : Finset (Fin n), J.card = d ∧ (gram U J).det ≠ 0

def ridgeMinimum {n d : ℕ} (U : RMat n d) (t : ℝ) : ℝ :=
  sInf (costSet d (fun _ => True) (fun J => ridgeCost U J t))

private theorem basisSet_nonempty {n d : ℕ} {U : RMat n d} (h : hasBasis U) :
    (costSet d (fun J => (gram U J).det ≠ 0) (fun J => (gram U J)⁻¹.trace)).Nonempty := by
  obtain ⟨J, hJ, hd⟩ := h
  exact ⟨_, J, hJ, hd, rfl⟩

theorem ridgeMinimum_le {n d : ℕ} {U : RMat n d} (h : hasBasis U) {t : ℝ} (ht : 0 < t) :
    ridgeMinimum U t ≤ basisCost U := by
  have hh := (basisSet_nonempty h).csInf_mem (costSet_finite _ _)
  obtain ⟨J, hJ, hd, hv⟩ := hh
  change basisCost U = _ at hv
  rw [hv]
  apply le_trans _ (ridgeCost_le_inverseTrace U J hd ht)
  exact csInf_le (costSet_finite _ _).bddBelow ⟨J, hJ, trivial, rfl⟩

/-- Finite minimization includes all regularized row blocks, and discards exactly the
singular blocks in the limit. -/
theorem ridgeMinimum_tendsto {n d : ℕ} {U : RMat n d} (h : hasBasis U) :
    Tendsto (ridgeMinimum U) (𝓝[>] 0) (𝓝 (basisCost U)) := by
  classical
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have ev (J : Finset (Fin n)) : ∀ᶠ t in 𝓝[>] (0 : ℝ), J.card = d → a < ridgeCost U J t := by
      by_cases hj : J.card = d
      · by_cases hd : (gram U J).det = 0
        · exact ((ridgeCost_tendsto_atTop U J hd).eventually_gt_atTop a).mono fun _ hv _ => hv
        · have hl : basisCost U ≤ (gram U J)⁻¹.trace :=
            csInf_le (costSet_finite _ _).bddBelow ⟨J, hj, hd, rfl⟩
          exact ((tendsto_order.mp (ridgeCost_tendsto U J hd)).1 _ (ha.trans_le hl)).mono
            fun _ hv _ => hv
      · exact Eventually.of_forall fun _ hbad => (hj hbad).elim
    filter_upwards [Filter.eventually_all.mpr ev] with t hAll
    apply (costSet_finite _ _).lt_csInf_iff _ |>.mpr
    · rintro _ ⟨J, hj, _, rfl⟩
      exact hAll J hj
    · obtain ⟨J, hj, _⟩ := h
      exact ⟨_, J, hj, trivial, rfl⟩
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ridgeMinimum_le h ht).trans_lt hb

/-- Extremal regularized square-basis value across all Parseval frames. -/
def ridgeSup (n d : ℕ) (t : ℝ) : ℝ :=
  sSup {v | ∃ U : RMat n d, Parseval U ∧ v = ridgeMinimum U t}

private theorem ridgeSup_bounds {n d : ℕ}
    (hex : ∃ U : RMat n d, Parseval U)
    (hbas : ∀ U : RMat n d, Parseval U → hasBasis U)
    (hbdd : BddAbove {r | ∃ U : RMat n d, Parseval U ∧ r = basisCost U})
    {t : ℝ} (ht : 0 < t) :
    ridgeSup n d t ≤ B n d ∧ ∀ U : RMat n d, Parseval U → ridgeMinimum U t ≤ ridgeSup n d t := by
  have hbound {v : ℝ} (hv : v ∈ {v | ∃ U : RMat n d, Parseval U ∧ v = ridgeMinimum U t}) :
      v ≤ B n d := by
    obtain ⟨U, hU, rfl⟩ := hv
    exact (ridgeMinimum_le (hbas U hU) ht).trans (le_csSup hbdd ⟨U, hU, rfl⟩)
  obtain ⟨U, hU⟩ := hex
  constructor
  · exact csSup_le ⟨_, U, hU, rfl⟩ fun _ hv => hbound hv
  · intro V hV
    exact le_csSup ⟨B n d, fun _ hv => hbound hv⟩ ⟨V, hV, rfl⟩

/-- Commute the supremum over orientations with the one-sided limit, without requiring
a maximizing orientation or uniform convergence. -/
theorem ridgeSup_tendsto_of_bounded {n d : ℕ}
    (hex : ∃ U : RMat n d, Parseval U)
    (hbas : ∀ U : RMat n d, Parseval U → hasBasis U)
    (hbdd : BddAbove {r | ∃ U : RMat n d, Parseval U ∧ r = basisCost U}) :
    Tendsto (ridgeSup n d) (𝓝[>] 0) (𝓝 (B n d)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨U₀, h₀⟩ := hex
    have hs : ({r | ∃ U : RMat n d, Parseval U ∧ r = basisCost U} : Set ℝ).Nonempty :=
      ⟨_, U₀, h₀, rfl⟩
    obtain ⟨_, ⟨U, hU, rfl⟩, hav⟩ := (lt_csSup_iff hbdd hs).mp ha
    have ev := (tendsto_order.mp (ridgeMinimum_tendsto (hbas U hU))).1 a hav
    filter_upwards [self_mem_nhdsWithin, ev] with t ht hlow
    exact hlow.trans_le ((ridgeSup_bounds ⟨U₀, h₀⟩ hbas hbdd ht).2 U hU)
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ridgeSup_bounds hex hbas hbdd ht).1.trans_lt hb

/-- A Parseval frame has a physical row basis, including in the presence of zero or repeated rows. -/
theorem parseval_hasBasis {n d : ℕ} (U : RMat n d) (hU : Parseval U) : hasBasis U := by
  classical
  have huRank : U.rank = d := by
    rw [← Matrix.rank_transpose_mul_self, show Uᵀ * U = 1 from hU, Matrix.rank_one, Fintype.card_fin]
  obtain ⟨s, _, _, hsSpan, hsInd⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℝ U.row) (Set.empty_subset (Set.univ : Set (Fin n)))
  let J := s.toFinset
  have hJ : (↑J : Set (Fin n)) = s := Set.coe_toFinset s
  have hlin : LinearIndependent ℝ (rows U J).row := by
    change LinearIndepOn ℝ U.row (↑J : Set (Fin n))
    rwa [hJ]
  have hr : Set.range (rows U J).row = U.row '' s := by
    rw [← hJ]
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.property, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have hsp : Submodule.span ℝ (Set.range (rows U J).row) = Submodule.span ℝ (Set.range U.row) := by
    rw [hr]
    apply le_antisymm
    · exact Submodule.span_mono (Set.image_subset_range _ _)
    · apply Submodule.span_le.mpr
      simpa only [Set.image_univ] using hsSpan
  have hRank : (rows U J).rank = d := by
    rw [Matrix.rank_eq_finrank_span_row, hsp, ← Matrix.rank_eq_finrank_span_row, huRank]
  have hcard : J.card = d := by simpa using hlin.rank_matrix.symm.trans hRank
  refine ⟨J, hcard, (det_iff_eigs U J).mpr ?_⟩
  intro i hi
  have hk := Fintype.card_subtype_lt (p := fun j : J => (gram_posSemidef U J).1.eigenvalues j ≠ 0)
    (not_ne_iff.mpr hi)
  rw [← (gram_posSemidef U J).1.rank_eq_card_non_zero_eigs] at hk
  change ((rows U J) * (rows U J)ᵀ).rank < _ at hk
  rw [Matrix.rank_self_mul_transpose, hlin.rank_matrix] at hk
  exact hk.false

theorem exists_parseval {n d : ℕ} (h : d ≤ n) : ∃ U : RMat n d, Parseval U := by
  classical
  let U : RMat n d := fun i j => if i = j.castLE h then 1 else 0
  refine ⟨U, ?_⟩
  unfold Parseval
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.one_apply,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (j.castLE h)]
  · simp [Fin.ext_iff]
  · intro i _ hi
    simp [hi]
  · simp

/-- The real Stiefel manifold is a closed subset of the entrywise unit cube. -/
theorem compact_parseval (n d : ℕ) : IsCompact {U : RMat n d | Parseval U} := by
  apply (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix.of_isClosed_subset
  · exact isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  · intro U hU i j
    have hdiag := congrArg (fun M : Square d => M j j) (show Uᵀ * U = 1 from hU)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hdiag
    have hi := Finset.single_le_sum (s := (Finset.univ : Finset (Fin n)))
      (f := fun k => U k j * U k j) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [hdiag] at hi
    exact ⟨by nlinarith, by nlinarith⟩

private theorem continuous_gram {n d : ℕ} (J : Finset (Fin n)) :
    Continuous (fun U : RMat n d => gram U J) := by
  have hh : Continuous (fun U : RMat n d => rows U J) :=
    continuous_matrix fun i j => continuous_apply_apply (i : Fin n) j
  exact hh.matrix_mul hh.matrix_transpose

theorem basisCost_bddAbove (n d : ℕ) :
    BddAbove {r | ∃ U : RMat n d, Parseval U ∧ r = basisCost U} := by
  classical
  have hu : UpperSemicontinuousOn (basisCost (n := n) (d := d)) {U : RMat n d | Parseval U} := by
    intro U hU b hb
    obtain ⟨J, hj, hd, hv⟩ := (basisSet_nonempty (parseval_hasBasis U hU)).csInf_mem (costSet_finite _ _)
    change basisCost U = _ at hv
    rw [hv] at hb
    have hdet := (continuous_gram (d := d) J).matrix_det
    have he : ∀ᶠ V in 𝓝 U, (gram V J).det ≠ 0 :=
      hdet.continuousAt.eventually_ne hd
    have hinv : ContinuousAt (fun V : RMat n d => (gram V J)⁻¹) U := by
      apply ContinuousAt.comp _ (continuous_gram J).continuousAt
      apply continuousAt_matrix_inv
      simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ hd)
    have htr : ContinuousAt (fun V : RMat n d => (gram V J)⁻¹.trace) U :=
      (continuous_id.matrix_trace.continuousAt.comp hinv)
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [he, htr.eventually (gt_mem_nhds hb)] with V hdV hvV
    exact (csInf_le (costSet_finite _ _).bddBelow ⟨J, hj, hdV, rfl⟩ : basisCost V ≤ _).trans_lt hvV
  obtain ⟨b,hb⟩ := hu.bddAbove_of_isCompact (compact_parseval n d)
  exact ⟨b, by rintro _ ⟨U,hU,rfl⟩; exact hb ⟨U,hU,rfl⟩⟩

/-- The numerator of the matched projector ratio tends to the worst physical basis cost. -/
theorem ridgeSup_tendsto {n d : ℕ} (h : d ≤ n) :
    Tendsto (ridgeSup n d) (𝓝[>] 0) (𝓝 (B n d)) :=
  ridgeSup_tendsto_of_bounded (exists_parseval h) parseval_hasBasis (basisCost_bddAbove n d)

end
end VolumePaper.ProjectorLimit

