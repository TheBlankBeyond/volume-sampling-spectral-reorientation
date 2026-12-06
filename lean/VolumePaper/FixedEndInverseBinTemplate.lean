import VolumePaper.FixedEndInverseBinCounts
import VolumePaper.FixedEndSelectedDesign
import VolumePaper.FixedEndSupportGames

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators Classical
noncomputable section

/-- A near-optimal ordinary inverse law, implemented on exactly h bins,
protects every repeated k-word. The error is uniform in head strength and
requires only h greater than the ordinary support ceiling. -/
theorem inverse_template_on_bins {h r k : ℕ} (hr : 0<r) (size : (r+1).choose 2+1<h)
    (s : ℝ) (hs : 0<s) (B : Square r) (C : ℝ) (hC : C< inverseGame k s B) :
    ∃ V : RMat h r,Parseval V ∧ ∀ f : Fin k → Fin h,
      C-(((r+1).choose 2+1:ℕ):ℝ)/h*((r:ℝ)/s)<
        inverseRidge s B ((Real.sqrt (h:ℝ) • V).submatrix f id) := by
  let D := (r+1).choose 2+1
  have crit := EReal.coe_lt_coe_iff.mpr hC
  rw [inverse_game_real s hs,inverse_support_game hr] at crit
  obtain ⟨z,⟨m,p,W,mD,iso,rfl⟩,big⟩ := lt_sSup_iff.mp crit
  have mp : 0<m := by
    by_contra h
    have eq : m=0 := by omega
    subst m
    have q := iso.mass
    simp at q
  have md : m≤D := mD
  have mh : m<h := lt_of_le_of_lt md size
  have hr' : 0<(h:ℝ) := by exact_mod_cast mp.trans mh
  have rows (g : Fin k → Fin m) : C< inverseRidge s B (W.submatrix g id) :=
    EReal.coe_lt_coe_iff.mp (big.trans_le (iInf_le _ g))
  obtain ⟨b,bs,bp,low⟩ := inverse_positive_bin_counts mp mh p iso.positive iso.mass
  let E : (Σ j : Fin m,Fin (b j)) ≃ Fin h := Fintype.equivFinOfCardEq (by simp [bs])
  let U : RMat m r := fun j a => Real.sqrt (p j)*W j a
  let V := PairEnd.repeatedRows U b E
  refine ⟨V,PairEnd.repeated_rows_parseval U (law_signal_parseval W p iso) b bp E,?_⟩
  intro f
  let g (j : Fin k) := (E.symm (f j)).1
  let d (j : Fin m) := Real.sqrt (h:ℝ)*Real.sqrt (p j)/Real.sqrt (b j:ℝ)
  let c := ((h:ℝ)-m)/h
  have cp : 0<c := div_pos (sub_pos.mpr (by exact_mod_cast mh)) hr'
  have c1 : c≤1 := (div_le_one hr').mpr (sub_le_self _ (Nat.cast_nonneg _))
  have weight j : c*(d j)^2≤1 := by
    have br : 0<(b j:ℝ) := by exact_mod_cast bp j
    simp only [d,div_pow,mul_pow,Real.sq_sqrt hr'.le,Real.sq_sqrt (iso.positive j).le,Real.sq_sqrt br.le]
    rw [←mul_div_assoc,div_le_one br]
    have eq : c*((h:ℝ)*p j)=((h:ℝ)-m)*p j := by dsimp [c]; field_simp
    rw [eq]
    exact low j
  have loss := inverse_word_attenuation_lower s hs B W g d c cp c1 weight
  have eq : (Real.sqrt (h:ℝ) • V).submatrix f id=
      Matrix.submatrix (fun j a => d j*W j a) g id := by
    ext j a
    change Real.sqrt (h:ℝ)*(Real.sqrt (p (g j))*W (g j) a/Real.sqrt (b (g j):ℝ))=
      Real.sqrt (h:ℝ)*Real.sqrt (p (g j))/Real.sqrt (b (g j):ℝ)*W (g j) a
    ring
  rw [eq]
  apply lt_of_lt_of_le _ loss
  have gap : 1-c=(m:ℝ)/h := by dsimp [c]; field_simp; ring
  have delta : (m:ℝ)/h*((r:ℝ)/s)≤(D:ℝ)/h*((r:ℝ)/s) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast md) hr'.le)
      (div_nonneg (Nat.cast_nonneg r) hs.le)
  rw [gap]
  change C-(D:ℝ)/h*((r:ℝ)/s)<_
  linarith only [delta,rows g]

end
end VolumePaper.FixedEnd

