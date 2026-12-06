import VolumePaper.FixedEndEffectiveDimension

namespace VolumePaper.FixedEnd
open Filter Finset VolumePaper.Model
open scoped Topology

/-- Executable least-witness search. Its only computational argument is the
Boolean decision procedure. The existence proof is erased during execution. -/
def firstAcceptedDimension (test : ℕ → Bool) (h : ∃ n,test n=true) : ℕ := Nat.find h

theorem first_accepted_dimension_spec (test : ℕ → Bool) (h : ∃ n,test n=true) :
    test (firstAcceptedDimension test h)=true := Nat.find_spec h

/-- Exact interface for an implementation of finite real quantifier
elimination. The previous theorem proves termination for this *particular*
sentence, uniformly over all dimensions, ranks, and physical spectra. -/
def dimensionFromDecision {k p q : ℕ} (hk : 0<k) (hp : 0<p) (hq : 0<q)
    (test : ℕ → Bool) (correct : ∀ n,test n=true ↔ dimensionTest k p q n) : ℕ :=
  firstAcceptedDimension test (by
    obtain ⟨n,hn⟩ := (effective_dimension_test hk hp hq).1.exists
    exact ⟨n,(correct n).mpr hn⟩)

theorem dimension_from_decision_spec {k p q : ℕ} (hk : 0<k) (hp : 0<p) (hq : 0<q)
    (test : ℕ → Bool) (correct : ∀ n,test n=true ↔ dimensionTest k p q n) :
    ∀ N≥dimensionFromDecision hk hp hq test correct,
      |C N k-directInfimum k (Set.Iic (effectiveDirectCutoff k q))|<(p:ℝ)/q ∧
      |C N (N-k)-inverseInfimum k (Set.Iic (effectiveInverseCutoff k (effectiveWorkingSize k q)))|<(p:ℝ)/q := by
  let n := dimensionFromDecision hk hp hq test correct
  have pass : test n=true := first_accepted_dimension_spec test _
  exact (effective_dimension_test hk hp hq).2 n ((correct n).mp pass)

noncomputable section
open scoped Classical

def finitePrefix (k n : ℕ) (F : ℕ → ℝ) : ℝ :=
  sInf (insert 1 (F '' (Set.Ioo k n)))

def allDimensionInfimum (k : ℕ) (F : ℕ → ℝ) : ℝ := sInf (F '' Set.Ioi k)

/-- A finite prefix and a certified tail bracket yield an equally accurate
estimate of the infimum over all dimensions, even if the prefix is empty. -/
theorem all_dimension_prefix_bound {k n : ℕ} (F : ℕ → ℝ)
    (bounds : ∀ j,k<j → 0≤F j ∧ F j≤1)
    (g ε : ℝ) (ep : 0≤ε) (tail : ∀ N≥n, k<N → |F N-g|≤ε) :
    |allDimensionInfimum k F-min (finitePrefix k n F) g|≤ε := by
  let P := insert (1:ℝ) (F '' (Set.Ioo k n))
  let A := F '' (Set.Ioi k)
  have pa : P.Nonempty := ⟨1,Set.mem_insert _ _⟩
  have aa : A.Nonempty := ⟨_,k+1,Nat.lt_succ_self _,rfl⟩
  have pb : BddBelow P := by
    refine ⟨0,fun y hy => ?_⟩
    rcases hy with eq|⟨j,hj,rfl⟩
    · simpa [eq] using (zero_le_one : (0:ℝ)≤1)
    · exact (bounds j hj.1).1
  have ab : BddBelow A := by
    refine ⟨0,?_⟩
    rintro y ⟨j,hj,rfl⟩
    exact (bounds j hj).1
  have a1 : sInf A≤1 := (csInf_le ab (show F (k+1)∈A from ⟨_,Nat.lt_succ_self _,rfl⟩)).trans
    (bounds (k+1) (Nat.lt_succ_self _)).2
  have aP : sInf A≤sInf P := by
    apply le_csInf pa
    rintro y (ry|⟨j,hj,rfl⟩)
    · rwa [ry]
    · exact csInf_le ab ⟨j,hj.1,rfl⟩
  have aG : sInf A≤g+ε := by
    let j := max (k+1) n
    have kj : k<j := (Nat.lt_succ_self _).trans_le (le_max_left _ _)
    have tj := (abs_le.mp (tail j (le_max_right _ _) kj)).2
    exact (csInf_le ab (show F j∈A from ⟨_,kj,rfl⟩)).trans (by linarith only [tj])
  have below : min (sInf P) g-ε≤sInf A := by
    apply le_csInf aa
    rintro _ ⟨j,kj,rfl⟩
    by_cases jn : j<n
    · have low := csInf_le pb (show F j∈P from Set.mem_insert_of_mem _ ⟨j,⟨kj,jn⟩,rfl⟩)
      linarith only [low,ep,min_le_left (sInf P) g]
    · have low := (abs_le.mp (tail j (le_of_not_gt jn) kj)).1
      linarith only [low,min_le_right (sInf P) g]
  change |sInf A-min (sInf P) g|≤ε
  apply abs_le.mpr
  constructor
  · linarith only [below]
  · rcases le_total (sInf P) g with p|p
    · rw [min_eq_left p]; linarith only [aP,ep]
    · rw [min_eq_right p]; linarith only [aG]

theorem effective_all_dimension_infima {k p q n : ℕ} (hk : 0<k) (hp : 0<p) (hq : 0<q)
    (test : dimensionTest k p q n) :
    let G := directInfimum k (Set.Iic (effectiveDirectCutoff k q))
    let H := inverseInfimum k (Set.Iic (effectiveInverseCutoff k (effectiveWorkingSize k q)))
    let F := fun N => C N k
    let J := fun N => C N (N-k)
    |allDimensionInfimum k F-min (finitePrefix k n F) G|≤(p:ℝ)/q ∧
    |allDimensionInfimum k J-min (finitePrefix k n J) H|≤(p:ℝ)/q := by
  have e : 0≤(p:ℝ)/q := by positivity
  have tail := (effective_dimension_test hk hp hq).2 n test
  have range {n k : ℕ} (kn : k<n) : 0≤C n k ∧ C n k≤1 := by
    constructor
    · apply le_csInf (show {z : ℝ | ∃ w : Fin n → ℝ,(∀ j,0<w j) ∧ z=rho w k}.Nonempty from
        ⟨_,fun _ => 1,fun _ => one_pos,rfl⟩)
      rintro _ ⟨w,hw,rfl⟩
      exact div_nonneg (universal_x_nonnegative kn.le w hw) (universal_y_positive kn w hw).le
    · exact (universal_C_le_rho kn (fun _ => 1) (fun _ => one_pos)).trans_eq (physical_flat_rho kn 1 one_pos)
  exact ⟨all_dimension_prefix_bound _ (fun j hj => range hj) _ _ e (fun N hn _ => (tail N hn).1.le),
    all_dimension_prefix_bound _ (fun j hj => range (by omega : j-k<j)) _ _ e (fun N hn _ => (tail N hn).2.le)⟩

/-- The same bounded-rank values approximate the two actual unrestricted
limits. This uses the full fixed-count convergence from Theorem 11.1. -/
theorem effective_unrestricted_limit_brackets {k p q : ℕ} (hk : 0<k) (hp : 0<p) (hq : 0<q) :
    let R := effectiveDirectCutoff k q
    let S := effectiveInverseCutoff k (effectiveWorkingSize k q)
    |directInfimum k Set.univ-directInfimum k (Set.Iic R)|≤(p:ℝ)/q ∧
    |inverseInfimum k Set.univ-inverseInfimum k (Set.Iic S)|≤(p:ℝ)/q := by
  let R := effectiveDirectCutoff k q
  let S := effectiveInverseCutoff k (effectiveWorkingSize k q)
  have dlim : Tendsto (fun n => C n k) atTop (𝓝 (directInfimum k Set.univ)) := by
    simpa only [directInfimum,unrestricted_direct_trial_values] using unrestricted_direct_limit hk
  have ilim := unrestricted_inverse_limit hk
  have bound := effective_dimension_test hk hp hq
  have tail : ∀ᶠ n : ℕ in atTop,
      |C n k-directInfimum k (Set.Iic R)|<(p:ℝ)/q ∧
      |C n (n-k)-inverseInfimum k (Set.Iic S)|<(p:ℝ)/q :=
    bound.1.mono (fun n h => bound.2 n h n le_rfl)
  exact ⟨le_of_tendsto ((dlim.sub_const _).abs) (tail.mono (fun n h => h.1.le)),
    le_of_tendsto ((ilim.sub_const _).abs) (tail.mono (fun n h => h.2.le))⟩

end
end VolumePaper.FixedEnd

