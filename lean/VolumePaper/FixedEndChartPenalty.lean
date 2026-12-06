import VolumePaper.FixedEndChartFit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Matrix.Normed

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model
open scoped Topology Matrix.Norms.Elementwise

section
variable {r k q n : ℕ}

private def rowSquareError {r n : ℕ} (A B : RMat r n) (p : Fin r → ℝ) : ℝ :=
  ∑ i, p i*∑ j, (A i j-B i j)^2

private theorem sq_error_nonneg (A B : RMat r n) (p : Fin r → ℝ) (hp : ∀ i,0≤p i) :
    0≤rowSquareError A B p := sum_nonneg fun i _ => mul_nonneg (hp i) (sum_nonneg fun j _ => sq_nonneg _)

private theorem sq_error_coord (A B : RMat r n) (p : Fin r → ℝ) (hp : ∀ i,0≤p i)
    (i : Fin r) (j : Fin n) : p i*(A i j-B i j)^2≤rowSquareError A B p := by
  have h : (A i j-B i j)^2≤∑ j,(A i j-B i j)^2 :=
    single_le_sum (f:=fun j => (A i j-B i j)^2) (fun j _=>sq_nonneg _) (mem_univ j)
  exact (mul_le_mul_of_nonneg_left h (hp i)).trans
    (single_le_sum (f:=fun h => p h*∑ j,(A h j-B h j)^2)
      (fun h _=>mul_nonneg (hp h) (sum_nonneg fun j _=>sq_nonneg _)) (mem_univ i))

private theorem sq_error_continuous (B : RMat r n) (p : Fin r → ℝ) :
    Continuous (fun A => rowSquareError A B p) := by
  unfold rowSquareError
  fun_prop

/-- Bounded values for arbitrarily hard row penalties imply an actual
feasible hard-row fit with the same finite cost. This covers infeasible
limits as well: a finite cap then cannot hold for every penalty. -/
theorem chart_finite_penalty_closed {r k q n : ℕ}
    (H : RMat r k) (J : RMat q k) (B : RMat r n) (C : RMat q n)
    (p : Fin q → ℝ) (hp : ∀ i,0<p i) (M : ℝ) :
    (∀ t : ℕ, ∃ D : RMat k n,
      ((t:ℝ)+1)*rowSquareError (H*D) B 1+rowSquareError (J*D) C p≤M) ↔
    ∃ D : RMat k n, H*D=B ∧ rowSquareError (J*D) C p≤M := by
  constructor
  · intro bounded
    choose D hd using bounded
    let X (t : ℕ) := (H*D t,J*D t)
    let e : RMat k n →ₗ[ℝ] (RMat r n × RMat q n) :=
      { toFun := fun D => (H*D,J*D)
        map_add' := fun D E => by simp [Matrix.mul_add]
        map_smul' := fun c D => by simp [Matrix.mul_smul] }
    let box₁ : Set (RMat r n) := {w | ∀ i j,
      w i j ∈ Set.Icc (B i j-Real.sqrt (max 0 M)) (B i j+Real.sqrt (max 0 M))}
    let box₂ : Set (RMat q n) := {w | ∀ i j,
      w i j ∈ Set.Icc (C i j-Real.sqrt (max 0 (M/p i))) (C i j+Real.sqrt (max 0 (M/p i)))}
    have c₁ : IsCompact box₁ := by
      exact isCompact_pi_infinite (s:=fun i : Fin r => {w : Fin n → ℝ | ∀ j,
        w j ∈ Set.Icc (B i j-Real.sqrt (max 0 M)) (B i j+Real.sqrt (max 0 M))})
        (fun i => isCompact_pi_infinite (s:=fun j : Fin n =>
          Set.Icc (B i j-Real.sqrt (max 0 M)) (B i j+Real.sqrt (max 0 M))) (fun _ => isCompact_Icc))
    have c₂ : IsCompact box₂ := by
      exact isCompact_pi_infinite (s:=fun i : Fin q => {w : Fin n → ℝ | ∀ j,
        w j ∈ Set.Icc (C i j-Real.sqrt (max 0 (M/p i))) (C i j+Real.sqrt (max 0 (M/p i)))})
        (fun i => isCompact_pi_infinite (s:=fun j : Fin n =>
          Set.Icc (C i j-Real.sqrt (max 0 (M/p i))) (C i j+Real.sqrt (max 0 (M/p i)))) (fun _ => isCompact_Icc))
    have hc := c₁.prod c₂
    have h1 t : rowSquareError (H*D t) B 1≤M/((t:ℝ)+1) :=
      (le_div_iff₀ (by positivity)).mpr (by
        have f := sq_error_nonneg (J*D t) C p (fun _ => (hp _).le)
        linarith only [hd t,f,mul_comm ((t:ℝ)+1) (rowSquareError (H*D t) B 1)])
    have h2 t : rowSquareError (J*D t) C p≤M := by
      have f := mul_nonneg (show 0≤(t:ℝ)+1 by positivity)
        (sq_error_nonneg (H*D t) B 1 (fun _ => zero_le_one))
      linarith only [hd t,f]
    have hm : 0≤M := (sq_error_nonneg (J*D 0) C p (fun _ => (hp _).le)).trans (h2 0)
    have fit t : X t ∈ box₁ ×ˢ box₂ := by
      have h₁ i j : ((H*D t) i j-B i j)^2≤max 0 M := by
        have s := sq_error_coord (H*D t) B (1 : Fin r → ℝ) (fun _ => zero_le_one) i j
        have top : M/((t:ℝ)+1)≤M := (div_le_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) t])
        have ss : ((H*D t) i j-B i j)^2≤rowSquareError (H*D t) B 1 := by
          simpa only [Pi.one_apply,one_mul] using s
        exact ss.trans ((h1 t).trans (top.trans (le_max_right _ _)))
      have h₂ i j : ((J*D t) i j-C i j)^2≤max 0 (M/p i) := by
        have s := sq_error_coord (J*D t) C p (fun _ => (hp _).le) i j
        apply le_trans _ (le_max_right _ _)
        exact (le_div_iff₀ (hp i)).mpr (by simpa [mul_comm] using s.trans (h2 t))
      refine ⟨fun i j => ⟨?_,?_⟩, fun i j => ⟨?_,?_⟩⟩
      · change B i j-Real.sqrt (max 0 M) ≤ (H*D t) i j
        have d := Real.le_sqrt_of_sq_le (show (-((H*D t) i j-B i j))^2≤max 0 M by
          rw [neg_sq]; exact h₁ i j)
        linarith only [d]
      · change (H*D t) i j ≤ B i j+Real.sqrt (max 0 M)
        have d := Real.le_sqrt_of_sq_le (h₁ i j)
        linarith only [d]
      · change C i j-Real.sqrt (max 0 (M/p i)) ≤ (J*D t) i j
        have d := Real.le_sqrt_of_sq_le (show (-((J*D t) i j-C i j))^2≤max 0 (M/p i) by
          rw [neg_sq]; exact h₂ i j)
        linarith only [d]
      · change (J*D t) i j ≤ C i j+Real.sqrt (max 0 (M/p i))
        have d := Real.le_sqrt_of_sq_le (h₂ i j)
        linarith only [d]
    letI : FirstCountableTopology (RMat r n) := inferInstanceAs (FirstCountableTopology (Fin r → Fin n → ℝ))
    letI : FirstCountableTopology (RMat q n) := inferInstanceAs (FirstCountableTopology (Fin q → Fin n → ℝ))
    obtain ⟨a,_,φ,φm,ht⟩ := hc.tendsto_subseq fit
    have closed : IsClosed (Set.range e) := by
      rw [←LinearMap.coe_range]
      exact e.range.closed_of_finiteDimensional
    obtain ⟨E,eq⟩ : a ∈ Set.range e := closed.mem_of_tendsto ht
      (Eventually.of_forall (fun t => ⟨D (φ t),rfl⟩))
    have hD : Tendsto (fun t => rowSquareError (H*D (φ t)) B 1) atTop
        (𝓝 (rowSquareError a.1 B 1)) :=
      (sq_error_continuous B 1).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp ht)
    have hE : Tendsto (fun t => rowSquareError (J*D (φ t)) C p) atTop
        (𝓝 (rowSquareError a.2 C p)) :=
      (sq_error_continuous C p).continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp ht)
    have invseq : Tendsto (fun t => M/((φ t:ℝ)+1)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,one_mul,mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp φm.tendsto_atTop).const_mul M
    have zero : rowSquareError a.1 B 1=0 := le_antisymm
      (le_of_tendsto_of_tendsto' hD invseq (fun t => h1 (φ t)))
      (sq_error_nonneg _ _ _ (fun _ => zero_le_one))
    have full : a.1=B := by
      ext i j
      have g := sq_error_coord a.1 B (1 : Fin r → ℝ) (fun _ => zero_le_one) i j
      rw [zero] at g
      have he : (a.1 i j-B i j)^2≤0 := by simpa using g
      nlinarith only [he,sq_nonneg (a.1 i j-B i j)]
    refine ⟨E,?_,?_⟩
    · exact (congrArg Prod.fst eq).trans full
    · have h := le_of_tendsto' hE (fun t => h2 (φ t))
      have second : J*E=a.2 := congrArg Prod.snd eq
      rw [second]
      exact h
  · rintro ⟨D,rfl,low⟩ t
    refine ⟨D,?_⟩
    simpa [rowSquareError] using low

/-- A finite family of choices has one common hard-row penalty above
any threshold strictly below all its constrained feasible costs. -/
theorem chart_common_finite_penalty {ι : Type*} [Fintype ι] {r k q n : ℕ}
    (H : ι→RMat r k) (J : ι→RMat q k) (B : RMat r n) (C : RMat q n)
    (p : Fin q→ℝ) (hp : ∀ i,0<p i) (L : ℝ)
    (gap : ∀ i (D : RMat k n),H i*D=B → L<rowSquareError (J i*D) C p) :
    ∃ T : ℕ, ∀ i (D : RMat k n),
      L<((T:ℝ)+1)*rowSquareError (H i*D) B 1+rowSquareError (J i*D) C p := by
  classical
  have low i : ∃ t : ℕ,∀ D : RMat k n,
      L<((t:ℝ)+1)*rowSquareError (H i*D) B 1+rowSquareError (J i*D) C p := by
    by_contra! impossible
    obtain ⟨D,h,le⟩ := (chart_finite_penalty_closed (H i) (J i) B C p hp L).mp impossible
    exact (gap i D h).not_ge le
  choose t ht using low
  refine ⟨univ.sup t,fun i D => (ht i D).trans_le ?_⟩
  have t' : (t i:ℝ)≤(univ.sup t:ℕ) := by exact_mod_cast le_sup (mem_univ i)
  have E : 0≤ rowSquareError (H i*D) B 1 :=
    sq_error_nonneg _ _ _ (fun _ => zero_le_one)
  apply add_le_add_left
  exact mul_le_mul_of_nonneg_right (add_le_add_left t' 1) E

#print axioms chart_finite_penalty_closed
#print axioms chart_common_finite_penalty

end
end VolumePaper.FixedEnd
