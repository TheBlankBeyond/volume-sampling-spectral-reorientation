import VolumePaper.FixedEndInverseDustError
import VolumePaper.FixedEndTrialScale
import VolumePaper.FixedEndDirectNormalization

namespace VolumePaper.FixedEnd
open Finset VolumeGeneral VolumePaper.Model
noncomputable section

theorem retained_coefficient_floor {n k : ℕ} (hk : k<n) (v : Fin n→ℝ) (hv : ∀ i,0<v i)
    (τ : ℝ) (mass : ∀ I : Finset (Fin n),I.card=k → τ≤∑ j∈Iᶜ,v j) :
    τ*elementary v k≤((k:ℝ)+1)*elementary v (k+1) := by
  have lb : τ≤x v k := by
    apply x_lower_of_orientation hk.le v hv 1 (by simp [Orthogonal,Parseval])
    intro I hI
    rw [physical_diagonal_residual v hv]
    exact mass I hI
  have floor := lb.trans (VolumePaper.Diffuse.x_le_volume_mean hk v hv)
  change τ≤((k:ℝ)+1)*elementary v (k+1)/elementary v k at floor
  exact (le_div_iff₀ (universal_elementary_positive hk.le v hv)).mp floor

/-- The loss from replacing the far part and inserting a phantom mass is
controlled by one relative error. No estimate on the largest retained
head weight is required. -/
theorem inverse_dust_ratio_bound {r q l : ℕ} (hl : 0<l) (ht : l≤r+q)
    (a : Fin r→ℝ) (ha : ∀ i,0<a i) (w : Fin q→ℝ) (hw : ∀ i,0<w i)
    (band : List ℝ) (positive : ∀ u ∈ band,0<u)
    (δ τ A : ℝ) (hδ : 0<δ) (hτ : 0<τ) (hA : 0≤A) (wA : ∀ i,w i≤A)
    (mass : ∀ I : Finset (Fin (r+q)),I.card<l → τ≤∑ j∈Iᶜ,(Fin.addCases a w : Fin (r+q) → ℝ) j)
    (B : ℝ) (error : (l:ℝ)*δ/τ+(l:ℝ)*((l:ℝ)-1)*A*(∑ i,w i)/(2*τ^2)≤B) (hB : B<1) :
    let s := (∑ i,w i)+δ
    let X := List.ofFn a++List.ofFn w
    let d := esp (band++X) (l:ℤ)/esp (band++X) ((l-1:ℕ):ℤ)
    trialCoefficientAt a s l/trialCoefficientAt a s (l-1)≤d/(1-B) := by
  let S := ∑ i,w i
  let s := S+δ
  let R := ∑ i,(w i)^2
  let X := List.ofFn a++List.ofFn w
  let E (j : ℕ) := esp X (j:ℤ)
  let D (j : ℕ) := trialCoefficientAt a s j
  have sp : 0<s := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => (hw i).le) hδ
  have ap (u : ℝ) (hu : u∈X) : 0<u := by
    rcases List.mem_append.mp hu with h|h
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact ha i
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact hw i
  have ex (j) : E j=elementary (Fin.addCases a w) j := by
    change esp X (j:ℤ)=_
    have e : X=List.ofFn (Fin.addCases a w : Fin (r+q) → ℝ) := by
      rw [List.ofFn_add]
      dsimp only [X]
      congr 1
      · apply congrArg List.ofFn
        funext i
        change a i=Fin.addCases a w (Fin.castAdd q i)
        rw [Fin.addCases_left]
      · apply congrArg List.ofFn
        funext i
        rw [Fin.addCases_right]
    rw [e,universal_esp_ofFn]
  have vc : ∀ i : Fin (r+q),0<(Fin.addCases a w : Fin (r+q) → ℝ) i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using ha j
    · simpa using hw j
  have ep (j) (h : j≤r+q) : 0<E j := by
    rw [ex]
    exact universal_elementary_positive h _ vc
  have dp j : 0<D j := trial_coefficient_positive a ha s sp j
  have lower (j : ℕ) (hj : j<l) : τ*E j≤((j:ℝ)+1)*E (j+1) := by
    rw [ex,ex]
    exact retained_coefficient_floor (hj.trans_le ht) _ vc τ
      (fun I hI => mass I (hI ▸ hj))
  have compare (j : ℕ) : E (j+1)*D j≤E j*D (j+1) := by
    have c := inverse_dust_adjacent_dominates w (fun i => (hw i).le) s sp
      (by dsimp only [s,S]; linarith) (List.ofFn a)
      (List.forall_mem_ofFn_iff.mpr (fun i => (ha i).le)) j
    rw [trial_head_product,←show ((j+1:ℕ):ℤ)=(j:ℤ)+1 by simp,trial_head_product] at c
    exact c
  have dlow (j : ℕ) (hj : j<l) : τ*D j≤((j:ℝ)+1)*D (j+1) := by
    apply (mul_le_mul_iff_left₀ (ep j (hj.le.trans ht))).mp
    have z := mul_le_mul_of_nonneg_right (lower j hj) (dp j).le
    have w := mul_le_mul_of_nonneg_left (compare j) (by positivity : 0≤(j:ℝ)+1)
    nlinarith only [z,w]
  have Rn : 0≤R := sum_nonneg (fun _ _ => sq_nonneg _)
  have Rb : R≤A*S := by
    dsimp only [R,S]
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [sq,mul_comm A]
      exact mul_le_mul_of_nonneg_left (wA i) (hw i).le
  have err := inverse_head_dust_coefficient_defect w (fun i => (hw i).le) δ hδ.le
    (List.ofFn a) (List.forall_mem_ofFn_iff.mpr (fun i => (ha i).le)) (l:ℤ)
  have low : (1-B)*D l≤E l := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
    have j1 : (l:ℤ)-1=(m:ℤ) := by omega
    have c1 : D m≤(l:ℝ)*D l/τ := by
      apply (le_div_iff₀ hτ).mpr
      have z := dlow m (by omega)
      push_cast [hm]
      simpa only [hm,Nat.cast_succ,mul_comm τ] using z
    obtain ⟨err₀,err⟩ := err
    dsimp only at err
    rw [trial_head_product,j1,trial_head_product] at err
    change D l-E l≤δ*D m+(R/2)*headProduct (List.ofFn a) (poissonCoefficient s) ((l:ℤ)-2) at err
    have g1 := mul_le_mul_of_nonneg_left c1 hδ.le
    cases m with
    | zero =>
      have nn : (l:ℤ)-2<0 := by omega
      have q0 (j : ℤ) (h : j<0) : headProduct (List.ofFn a) (poissonCoefficient s) j=0 := by
        generalize List.ofFn a=H
        induction H generalizing j with
        | nil => simp [headProduct,poissonCoefficient,h]
        | cons u H ih => simp [headProduct,ih _ h,ih _ (by omega : j-1<0)]
      have b : (l:ℝ)*δ/τ≤B := by simpa [hm] using error
      rw [q0 _ nn,mul_zero,add_zero] at err
      have b' := mul_le_mul_of_nonneg_right b (dp l).le
      have eq : δ*((l:ℝ)*D l/τ)=((l:ℝ)*δ/τ)*D l := by ring
      rw [eq] at g1
      linarith only [err,g1,b']
    | succ m =>
      have j2 : (l:ℤ)-2=(m:ℤ) := by omega
      rw [j2,trial_head_product] at err
      have c2 : D m≤((l:ℝ)-1)*D (m+1)/τ := by
        apply (le_div_iff₀ hτ).mpr
        have z := dlow m (by omega)
        have e : (l:ℝ)-1=(m:ℝ)+1 := by
          have h : l=m+2 := by omega
          rw [h]
          push_cast
          ring
        simpa only [e,mul_comm τ] using z
      have lm : 0≤(l:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1≤l by omega))
      have tot : D m≤((l:ℝ)-1)*(l:ℝ)*D l/τ^2 := by
        refine c2.trans ?_
        have b := mul_le_mul_of_nonneg_left c1 lm
        have c := div_le_div_of_nonneg_right b hτ.le
        convert c using 1 <;> ring
      have g2 := mul_le_mul_of_nonneg_left tot (by linarith : 0≤R/2)
      have g3 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right Rb (by norm_num : (0:ℝ)≤2))
        (div_nonneg (mul_nonneg (mul_nonneg lm (Nat.cast_nonneg l)) (dp l).le) (sq_nonneg τ))
      change D l-E l≤δ*D (m+1)+R/2*D m at err
      change (l:ℝ)*δ/τ+(l:ℝ)*((l:ℝ)-1)*A*S/(2*τ^2)≤B at error
      have e := mul_le_mul_of_nonneg_right error (dp l).le
      calc
        _ ≤ D l-(δ*D (m+1)+R/2*D m) := by
          have w := add_le_add g1 (g2.trans g3)
          have z : δ*((l:ℝ)*D l/τ) + A*S/2*(((l:ℝ)-1)*(l:ℝ)*D l/τ^2)=
              ((l:ℝ)*δ/τ+(l:ℝ)*((l:ℝ)-1)*A*S/(2*τ^2))*D l := by ring
          rw [z] at w
          linarith only [w,e]
        _ ≤ _ := by linarith only [err]
  have ene : 0<E (l-1) := ep _ (by omega)
  have de : E (l-1)≤D (l-1) := by
    have h := (inverse_head_dust_coefficient_defect w (fun i => (hw i).le) δ hδ.le
      (List.ofFn a) (List.forall_mem_ofFn_iff.mpr (fun i => (ha i).le)) ((l-1:ℕ):ℤ)).1
    change 0≤headProduct (List.ofFn a) (poissonCoefficient s) ((l-1:ℕ):ℤ)-E (l-1) at h
    rw [trial_head_product] at h
    exact sub_nonneg.mp h
  have bandOrder : E l/E (l-1)≤esp (band++X) (l:ℤ)/esp (band++X) ((l-1:ℕ):ℤ) := by
    have b := (finite_band_mean band X positive ap (k:=l-1) (by simp [X]; omega)).1
    unfold listMean at b
    rw [show ((l-1:ℕ):ℤ)+1=(l:ℤ) by omega] at b
    change (((l-1:ℕ):ℝ)+1)*(E l/E (l-1))≤_ at b
    exact (mul_le_mul_iff_right₀ (by positivity : 0<((l-1:ℕ):ℝ)+1)).mp b
  change D l/D (l-1)≤_
  have pB : 0<1-B := sub_pos.mpr hB
  calc
    D l/D (l-1) ≤ D l/E (l-1) := div_le_div_of_nonneg_left (dp _).le ene de
    _ ≤ (E l/(1-B))/E (l-1) := div_le_div_of_nonneg_right
      ((le_div_iff₀ pB).mpr (by simpa only [mul_comm] using low)) ene.le
    _ = (E l/E (l-1))/(1-B) := by ring
    _ ≤ _ := div_le_div_of_nonneg_right bandOrder pB.le

#print axioms inverse_dust_ratio_bound

end
end VolumePaper.FixedEnd
