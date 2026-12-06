import VolumePaper.FixedEndSignalTransfer
import VolumePaper.FixedEndTrialScale

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumeGeneral
open scoped BigOperators Topology Classical
noncomputable section

theorem sum_beyond_initial {r t : ℕ} (v : Fin (r+t) → ℝ) :
    (∑ j∈(matchedPositions (Fin.castLEEmb (Nat.le_add_right r t)))ᶜ,v j)=
      ∑ i : Fin t,v (i.natAdd r) := by
  symm
  apply sum_bij (fun i _ => i.natAdd r)
  · intro i _
    rw [mem_compl,mem_initial_heads]
    simp
  · intro i _ j _ h
    have eq := congrArg Fin.val h
    simp only [Fin.val_natAdd] at eq
    exact Fin.ext (by omega)
  · intro j hj
    rw [mem_compl,mem_initial_heads] at hj
    exact ⟨⟨j.val-r,by have := j.isLt; omega⟩,mem_univ _,Fin.ext (by simp; omega)⟩
  · intros; rfl

def trialMeanAt {r : ℕ} (a : Fin r → ℝ) (s : ℝ) (k : ℕ) : ℝ :=
  ((k:ℝ)+1)*trialCoefficientAt a s (k+1)/trialCoefficientAt a s k

theorem retained_mean_le_trial {r t k : ℕ} (hk : k≤r+t) (w : Fin (r+t) → ℝ) (hv : ∀ j,0<w j)
    (s : ℝ) (hs : 0<s) (mass : ∑ i : Fin t,w (i.natAdd r)=s) :
    y w k≤trialMeanAt (fun i : Fin r => w (i.castAdd t)) s k := by
  let a (i : Fin r) := w (i.castAdd t)
  let b (i : Fin t) := w (i.natAdd r)
  have al : List.ofFn a++List.ofFn b=List.ofFn w := by rw [List.ofFn_add]; rfl
  have comp := dust_dominates_physical_mean b (fun i => (hv _).le) s hs mass (List.ofFn a)
    (List.forall_mem_ofFn_iff.mpr (fun j => (hv _).le)) k
  rw [al,show (k:ℤ)+1=((k+1:ℕ):ℤ) by norm_num,trial_head_product,trial_head_product,
    universal_esp_ofFn,universal_esp_ofFn] at comp
  change ((k:ℝ)+1)*elementary w (k+1)/elementary w k≤((k:ℝ)+1)*trialCoefficientAt a s (k+1)/trialCoefficientAt a s k
  rw [div_le_div_iff₀ (universal_elementary_positive hk w hv) (trial_coefficient_positive a (fun j => hv _) s hs k)]
  nlinarith only [mul_le_mul_of_nonneg_left comp (by positivity : 0≤(k:ℝ)+1)]

/-- Quantitative large-tail branch after the band has been removed.
The retained physical maximum protects the full finite-head trial, and
its genuine physical mean is bounded above by the exponential-dust mean. -/
theorem large_tail_trial {r t k : ℕ} (hr : 0<r) (hk : k≤r+t) (hsize : (r+1).choose 2≤r+t)
    (w : Fin (r+t) → ℝ) (hv : ∀ j,0<w j) (mono : Antitone w)
    (S : ℝ) (sp : 0<S) (mass : ∑ i : Fin t,w (i.natAdd r)=S)
    (δ p θ : ℝ) (δ0 : 0≤δ) (pp : 0<p) (hθ : 0<θ) (hθ2 : 2*θ<1)
    (cap : ∀ j∈(matchedPositions (Fin.castLEEmb (Nat.le_add_right r t)))ᶜ,w j/S≤δ)
    (a1 : ((r+1).choose 2:ℝ)*p≤θ) (a2 : ((r+1).choose 2:ℝ)*δ≤θ)
    (a3 : (k:ℝ)*δ/p≤θ) (a4 : (k:ℝ)*δ≤θ) :
    let a (j : Fin r) := w (j.castAdd t)
    (1-3*θ)*S*(1+(extendedDesign k (S • (diagonal a)⁻¹)).toReal)≤x w k ∧
      y w k≤trialMeanAt a S k := by
  let a (j : Fin r) := w (j.castAdd t)
  let v (j : Fin (r+t)) := w j/S
  let D := S • (diagonal a)⁻¹
  let d : ℝ := (r+1).choose 2
  have nonneg : 0≤(extendedDesign k D).toReal := EReal.toReal_nonneg (extended_design_nonneg D)
  have same : diagonal (fun j : Fin r => (v (Fin.castLEEmb (Nat.le_add_right r t) j))⁻¹)=D := by
    have inv : (diagonal a)⁻¹=diagonal (fun j => (a j)⁻¹) := by
      apply Matrix.inv_eq_right_inv; rw [diagonal_mul_diagonal,←diagonal_one]
      congr 1; funext j; exact mul_inv_cancel₀ (hv _).ne'
    dsimp only [D]
    rw [inv]
    ext i j
    by_cases e : i=j
    · subst j
      simp only [diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul]
      change (a i/S)⁻¹=S*(a i)⁻¹
      simp [div_eq_mul_inv]
    · simp [e]
  have floor := finite_signal_transfer hr (Nat.le_add_right r t) hk hsize v (fun i => div_pos (hv i) sp)
    (fun _ _ h => div_le_div_of_nonneg_right (mono h) sp.le) δ p δ0 pp cap
    (by rw [sum_beyond_initial]; simp only [v,←sum_div,mass,div_self sp.ne'])
    (by linarith) (by linarith)
  dsimp only at floor
  rw [same] at floor
  have xscale : x v k=x w k/S := by
    simpa [v,div_eq_mul_inv,mul_comm] using (physical_maximin_scale hk w hv S⁻¹ (inv_pos.mpr sp))
  rw [xscale] at floor
  refine ⟨?_,retained_mean_le_trial hk w hv S sp mass⟩
  change (1-3*θ)*S*(1+(extendedDesign k D).toReal)≤_
  have a1' : 0≤d*p := mul_nonneg (Nat.cast_nonneg _) pp.le
  have a23 : 0≤d*δ+(k:ℝ)*δ/p := add_nonneg (mul_nonneg (Nat.cast_nonneg _) δ0)
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) δ0) pp.le)
  have alpha : 1-3*θ≤(1-d*p)*(1-d*δ-(k:ℝ)*δ/p) := by
    change d*p≤θ at a1; change d*δ≤θ at a2
    nlinarith only [a1,a2,a3,mul_nonneg a1' a23]
  have low : (1-3*θ)*(1+(extendedDesign k D).toReal)≤x w k/S := by
    change 1-(k:ℝ)*δ+(1-d*p)*(1-d*δ-(k:ℝ)*δ/p)*(extendedDesign k D).toReal≤_ at floor
    nlinarith only [floor,mul_le_mul_of_nonneg_right alpha nonneg,a4,hθ]
  nlinarith only [(le_div_iff₀ sp).mp low]

end
end VolumePaper.FixedEnd
