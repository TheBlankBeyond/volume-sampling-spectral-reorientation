import VolumePaper.FixedEndInverseUpper
import VolumePaper.FixedEndInverseReserve
import VolumePaper.FixedEndInverseDustRatio
import VolumePaper.FixedEndBandSplit
import VolumePaper.FixedEndBands
import VolumePaper.MultiEndNormalize
import VolumePaper.PairEndConcentrationRigidity

namespace VolumePaper.FixedEnd
open Finset VolumePaper.Model
noncomputable section

theorem normalized_inverse_coefficient_cap {n l : ℕ} (hl : 0<l) (hn : l≤n)
    (w : Fin n→ℝ) (hw : ∀ i,0<w i) (ord : Antitone w) (S : massAfter w (l-1)=1) :
    elementary w l/elementary w (l-1)≤1 := by
  let h := (l-1:ℕ)
  let e : Fin h ⊕ Fin (n-h) ≃ Fin n := finSumFinEquiv.trans (finCongr (by dsimp [h]; omega))
  let head i := w (e (.inl i))
  let tail j := w (e (.inr j))
  have th : (∑ j,tail j)=massAfter w h := by
    have eq : ∑ j,tail j=∑ j∈univ.filter (fun j : Fin n => h ≤ j.val),w j := by
      apply sum_bij (fun j _ => e (.inr j))
      · intro j _
        simp only [mem_filter,mem_univ,true_and]
        change h≤h+j.val
        omega
      · intro i _ j _ h
        exact Sum.inr.inj (e.injective h)
      · intro j hj
        simp only [mem_filter,mem_univ,true_and] at hj
        refine ⟨⟨j.val-h,by have := j.isLt; omega⟩,mem_univ _,Fin.ext ?_⟩
        change h+(j.val-h)=j.val
        omega
      · intros
        rfl
    exact eq
  have ub := band_deletion_physical_mean (k:=h) (m:=h) (q:=n-h) le_rfl e w hw
  change y w h≤y head h+((h:ℝ)+1)*∑ j,tail j at ub
  have z : y head h=0 := by
    have en : elementary head (h+1)=0 := by
      unfold elementary
      rw [powersetCard_eq_empty.mpr (by simp)]
      simp
    simp [y,en]
  rw [z,zero_add,th,S,mul_one] at ub
  change ((h:ℝ)+1)*elementary w (h+1)/elementary w h≤(h:ℝ)+1 at ub
  rw [mul_div_assoc,show h+1=l by dsimp [h]; omega] at ub
  apply (mul_le_mul_iff_right₀ (by positivity : 0<(h:ℝ)+1)).mp
  simpa [h] using ub

/-- Normalize an arbitrary physical positive spectrum by the total inverse
mass after the largest l-1 reciprocal weights. -/
theorem normalized_sorted_inverse {n l : ℕ} (hl : 0<l) (hn : l≤n)
    (v : Fin n→ℝ) (hv : ∀ i,0<v i) :
    ∃ w : Fin n→ℝ,(∀ i,0<w i) ∧ Antitone w ∧
      (∑ j∈(matchedPositions (Fin.castLEEmb (Nat.sub_le l 1 |>.trans hn)))ᶜ,w j)=1 ∧
      rho (fun i => (w i)⁻¹) (n-l)=rho v (n-l) := by
  let σ := Tuple.sort (fun i => -(v i)⁻¹)
  let u i := (v (σ i))⁻¹
  have up i : 0<u i := inv_pos.mpr (hv _)
  have uo : Antitone u := fun _ _ h => neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(v i)⁻¹) h)
  let H := matchedPositions (Fin.castLEEmb (Nat.sub_le l 1 |>.trans hn))
  let S := ∑ j∈Hᶜ,u j
  have sp : 0<S := by
    apply sum_pos (fun i _ => up i)
    exact ⟨⟨l-1,by omega⟩,mem_compl.mpr (fun h => (Nat.lt_irrefl _) ((mem_initial_heads _ _).mp h))⟩
  let w i := S⁻¹*u i
  have wp i : 0<w i := mul_pos (inv_pos.mpr sp) (up i)
  have ord : Antitone w := fun _ _ h => mul_le_mul_of_nonneg_left (uo h) (inv_nonneg.mpr sp.le)
  have sum : (∑ j∈Hᶜ,w j)=1 := by
    simp only [w,←mul_sum]
    exact inv_mul_cancel₀ sp.ne'
  refine ⟨w,wp,ord,sum,?_⟩
  have wr : (fun i => (w i)⁻¹)=(fun i => S*(v ∘ σ) i) := by
    funext i
    simp [w,u,mul_inv, mul_comm]
  have s := VolumePaper.MultiEnd.positive_game_scale (Nat.sub_le n l) (v ∘ σ) (fun i => hv _) sp
  rw [wr,rho,s]
  have ys : y (fun i => S*(v ∘ σ) i) (n-l)=S*y (v ∘ σ) (n-l) := by
    simp only [y,universal_elementary_scale,pow_succ]
    have ep : elementary (v ∘ σ) (n-l)≠0 :=
      (universal_elementary_positive (Nat.sub_le _ _) _ (fun i => hv _)).ne'
    field_simp [sp.ne',ep]
  rw [ys,mul_div_mul_left _ _ sp.ne']
  exact VolumePaper.PairEnd.rho_permute v σ (n-l)

/-- Combines the physical omitted-row payoff with the capped-rank
coefficient comparison. Used only after a protective orientation gives
the actual lower bound on x/n. -/
theorem inverse_physical_ratio_from_trial {n l r : ℕ}
    (hl : 0<l) (hn : l≤n)
    (w : Fin n→ℝ) (hw : ∀ i,0<w i)
    (a : Fin r→ℝ) (ha : ∀ i,0<a i) (s : ℝ) (hs : 0<s)
    (f E B : ℝ) (hf : 0≤f) (he : 0≤E) (hb : 0≤B) (hB : B<1)
    (dsmall : elementary w l/elementary w (l-1)≤1)
    (coeff : trialCoefficientAt a s l/trialCoefficientAt a s (l-1)≤
      (elementary w l/elementary w (l-1))/(1-B))
    (physical : f*(inverseGame l s (Matrix.diagonal (fun j => Real.sqrt (a j)))-E)≤x (fun i => (w i)⁻¹) (n-l)/(n:ℝ)) :
    f*((1-B)*inverseTrialAt a s l-E)≤rho (fun i => (w i)⁻¹) (n-l) := by
  let d := elementary w l/elementary w (l-1)
  let P := x (fun i => (w i)⁻¹) (n-l)/(n:ℝ)
  let g := inverseGame l s (Matrix.diagonal (fun j => Real.sqrt (a j)))
  let z := trialCoefficientAt a s l/trialCoefficientAt a s (l-1)
  have pn : 0≤P := div_nonneg (universal_x_nonnegative (Nat.sub_le _ _) _
    (fun i => inv_pos.mpr (hw i))) (Nat.cast_nonneg _)
  have dp : 0<d := div_pos (universal_elementary_positive hn _ hw)
    (universal_elementary_positive (by omega) _ hw)
  have gp : 0≤g := inverse_game_nonnegative l s hs _
  have zlow : (1-B)*z≤d := by
    have c := (le_div_iff₀ (sub_pos.mpr hB)).mp coeff
    simpa only [mul_comm] using c
  have cmp : P*d≤rho (fun i => (w i)⁻¹) (n-l) := by
    rw [inverse_rho_from_mean hl hn w hw]
    apply mul_le_mul_of_nonneg_left _ pn
    have cp : 0<((n-l:ℕ)+1:ℝ) := by positivity
    have cn : ((n-l:ℕ)+1:ℝ)≤(n:ℝ) := by
      have h : n-l+1≤n := by omega
      exact_mod_cast h
    have q : 1≤(n:ℝ)/((n-l:ℕ)+1:ℝ) := (le_div_iff₀ cp).mpr (by simpa using cn)
    have iden : (n:ℝ)*elementary w l/(((n-l:ℕ)+1:ℝ)*elementary w (l-1))=
        ((n:ℝ)/((n-l:ℕ)+1:ℝ))*d := by
      unfold d
      rw [div_mul_div_comm,mul_comm (((n-l:ℕ):ℝ)+1) (elementary w (l-1))]
    rw [iden]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right q dp.le
  have A := mul_le_mul_of_nonneg_right physical dp.le
  have C := mul_le_mul_of_nonneg_right zlow gp
  have D := mul_le_mul_of_nonneg_left dsmall he
  unfold inverseTrialAt
  change f*((1-B)*(g*trialCoefficientAt a s l/trialCoefficientAt a s (l-1))-E)≤_
  rw [mul_div_assoc]
  change f*((1-B)*(g*z)-E)≤_
  apply le_trans _ cmp
  apply le_trans _ A
  change f*((1-B)*(g*z)-E) ≤ (f*(g-E))*d
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hf
  change E*d≤E*1 at D
  nlinarith only [C,D]

#print axioms normalized_sorted_inverse
#print axioms inverse_physical_ratio_from_trial

end
end VolumePaper.FixedEnd
