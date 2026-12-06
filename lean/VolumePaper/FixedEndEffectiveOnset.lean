import VolumePaper.FixedEndEffectivePhysicalBounds
import VolumePaper.FixedEndEffectiveTrialPolynomial

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology Classical
noncomputable section

def directPhysicalCap {r : ℕ} (a : Fin r → ℝ) (k : ℕ) (h T : ℝ) : ℝ :=
  (1+(1+h)*T)*trialCoefficientAt a 1 k / (((k:ℝ)+1)*((1-h)*trialCoefficientAt a 1 (k+1)))

def inversePhysicalCap {r : ℕ} (a : Fin r → ℝ) (k : ℕ) (h T : ℝ) : ℝ :=
  T*trialCoefficientAt a 1 k/((1-h)^3*trialCoefficientAt a 1 (k-1))

/-- This single finite test simultaneously bounds both original physical
problems for the specified unit-dust trials. -/
def physicalOnsetTest {r k : ℕ} (a : Fin r → ℝ) (n : ℕ) (c d : ℝ) : Prop :=
  r<n ∧ k<n ∧ (r+1).choose 2<n ∧
    ∃ h T U : ℝ,0<h ∧ h<1 ∧ (r:ℝ)≤h*(n-r:ℕ) ∧
    (∀ j,1≤h*(n-r:ℕ)*a j) ∧ ((k:ℝ)-1≤h*n) ∧
    (∀ j∈({k+1,k-1} : Finset ℕ),flatCoefficientError a j≤h*(n-r:ℕ)*trialCoefficientAt a 1 j) ∧
    (let t := 1-(((r+1).choose 2:ℕ):ℝ)/n
     finiteVirtualValue n (directRidge (k:=k) (diagonal a)⁻¹)<t*T ∧
     finiteVirtualValue n (inverseRidge (k:=k) 1 (diagonal (fun j => Real.sqrt (a j))))<t*U) ∧
    directPhysicalCap a k h T<c ∧ inversePhysicalCap a k h U<d

theorem physical_onset_test_sound {r k n : ℕ} (hk : 0<k) (a : Fin r → ℝ) (ha : ∀ j,0<a j)
    (c d : ℝ) (test : physicalOnsetTest (k:=k) a n c d) :
    ∀ N≥n,C N k<c ∧ C N (N-k)<d := by
  obtain ⟨rn,kn,room,h,T,U,hp,h1,dim,small,omitted,coeff,pass,tc,ud⟩ := test
  intro N nN
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (rn.le.trans nN)
  have bp : 0<b := by omega
  have kn' : k<r+b := by omega
  have br : (n-r:ℕ)≤b := by omega
  have hb := mul_le_mul_of_nonneg_left (show ((n-r:ℕ):ℝ)≤b by exact_mod_cast br) hp.le
  have gcoeff j (hj : j∈({k+1,k-1}:Finset ℕ)) : flatCoefficientError a j≤h*b*trialCoefficientAt a 1 j :=
    (coeff j hj).trans (mul_le_mul_of_nonneg_right hb (trial_coefficient_positive a ha 1 one_pos j).le)
  let D := (diagonal a)⁻¹
  let B := diagonal (fun j => Real.sqrt (a j))
  let t := 1-(((r+1).choose 2:ℕ):ℝ)/n
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have tp : 0<t := sub_pos.mpr ((div_lt_one np).mpr (by exact_mod_cast room))
  have ⟨fd,fi⟩ := finite_virtual_thinning (Nat.le_add_right r b) kn.le nN room D B
    (posDef_diagonal_iff.mpr ha).inv 1 one_pos
  have gg := (mul_lt_mul_iff_right₀ tp).mp (fd.trans_lt pass.1)
  have gi := (mul_lt_mul_iff_right₀ tp).mp (fi.trans_lt pass.2)
  have q := effective_direct_physical_bound bp kn' a ha h T hp.le h1 (dim.trans hb)
    (gcoeff _ (by simp)) gg.le
  have w := effective_inverse_physical_bound bp hk kn'.le a ha h U hp h1 (dim.trans hb)
    (fun j => (small j).trans (mul_le_mul_of_nonneg_right hb (ha j).le))
    (omitted.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast nN) hp.le)) (gcoeff _ (by simp)) gi.le
  exact ⟨q.trans_lt tc,w.trans_lt ud⟩

/-- Every pair of strict upper thresholds on the two positive flat trials
admits a finite certificate from a search over n. No rate of the virtual
game convergence is needed to prove that search terminates. -/
theorem physical_onset_test_eventually {r k : ℕ} (a : Fin r → ℝ) (ha : ∀ j,0<a j)
    (c d : ℝ) (dc : directTrialAt a 1 k<c) (idc : inverseTrialAt a 1 k<d) :
    ∀ᶠ n : ℕ in atTop,physicalOnsetTest (k:=k) a n c d := by
  let D := (diagonal a)⁻¹
  let B := diagonal (fun j => Real.sqrt (a j))
  let G := (extendedDesign k D).toReal
  let L := inverseGame k 1 B
  have positive j := trial_coefficient_positive a ha 1 one_pos j
  have low : ∀ᶠ h in 𝓝 (0:ℝ),directPhysicalCap a k h (G+h)<c := by
    have cont : ContinuousAt (fun h : ℝ => directPhysicalCap a k h (G+h)) 0 := by
      unfold directPhysicalCap
      apply ContinuousAt.div
      · fun_prop
      · fun_prop
      · simp only [sub_zero,one_mul,one_pow]
        positivity [positive (k+1),positive (k-1)]
    have eq : directPhysicalCap a k 0 (G+0)=directTrialAt a 1 k := by
      simp [directPhysicalCap,directTrialAt,D,G]
    exact cont.eventually_lt_const (eq.trans_lt dc)
  have high : ∀ᶠ h in 𝓝 (0:ℝ),inversePhysicalCap a k h (L+h)<d := by
    have cont : ContinuousAt (fun h : ℝ => inversePhysicalCap a k h (L+h)) 0 := by
      unfold inversePhysicalCap
      apply ContinuousAt.div
      · fun_prop
      · fun_prop
      · simp only [sub_zero,one_mul,one_pow]
        positivity [positive (k+1),positive (k-1)]
    have eq : inversePhysicalCap a k 0 (L+0)=inverseTrialAt a 1 k := by
      simp [inversePhysicalCap,inverseTrialAt,L,B]
    exact cont.eventually_lt_const (eq.trans_lt idc)
  have conditions : (∀ᶠ h in 𝓝[>] (0:ℝ), (directPhysicalCap a k h (G+h)<c ∧ inversePhysicalCap a k h (L+h)<d) ∧ h<1) := ((low.and high).and (gt_mem_nhds (by norm_num : (0:ℝ)<1))).filter_mono nhdsWithin_le_nhds
  obtain ⟨h,⟨⟨goodD,goodI⟩,h1⟩,hp'⟩ := (conditions.and (self_mem_nhdsWithin : Set.Ioi (0:ℝ)∈𝓝[>] (0:ℝ))).exists
  have hp : 0<h := hp'
  let t n := 1-(((r+1).choose 2:ℕ):ℝ)/(n:ℕ)
  have tests := (finite_virtual_search (k:=k) D B (posDef_diagonal_iff.mpr ha).inv 1 one_pos h hp).1
  have Bgrow : Tendsto (fun n : ℕ => ((n-r:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.mpr (fun z => eventually_atTop.mpr
      ⟨z+r,fun n hn => by omega⟩))
  have hb (x : ℝ) : ∀ᶠ n : ℕ in atTop,x≤h*(n-r:ℕ) := by
    filter_upwards [Bgrow.eventually_ge_atTop (x/h)] with n hn
    simpa only [mul_comm] using (div_le_iff₀ hp).mp hn
  have sa : ∀ᶠ n : ℕ in atTop,∀ j,1≤h*(n-r:ℕ)*a j := by
    rw [Filter.eventually_all]
    intro j
    filter_upwards [hb ((a j)⁻¹)] with n hi
    simpa only [div_eq_inv_mul,mul_one] using (div_le_iff₀ (ha j)).mp (by simpa [one_div] using hi : 1/a j≤h*(n-r:ℕ))
  let tags := ({k+1,k-1}:Finset ℕ)
  have cb : ∀ᶠ n : ℕ in atTop,∀ j∈tags,flatCoefficientError a j≤h*(n-r:ℕ)*trialCoefficientAt a 1 j := by
    apply (Filter.eventually_all_finset tags).mpr
    intro j _
    filter_upwards [hb (flatCoefficientError a j/trialCoefficientAt a 1 j)] with n hn
    exact (div_le_iff₀ (positive j)).mp hn
  filter_upwards [tests,hb r,hb ((k:ℝ)-1),sa,cb,eventually_gt_atTop r,
    eventually_gt_atTop k,eventually_gt_atTop ((r+1).choose 2)] with n test dim omit' sa' cb' rn kn room
  refine ⟨rn,kn,room,h,G+h,L+h,hp,h1,dim,sa',omit'.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.sub_le n r) hp.le),cb',?_,goodD,goodI⟩
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have tp : 0<t n := sub_pos.mpr ((div_lt_one np).mpr (by exact_mod_cast room))
  exact ⟨(div_lt_iff₀ tp).mp test.1 |>.trans_eq (mul_comm _ _),
    (div_lt_iff₀ tp).mp test.2 |>.trans_eq (mul_comm _ _)⟩

end
end VolumePaper.FixedEnd

