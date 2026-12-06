import VolumePaper.PairSharpOmissionOrbit
import VolumePaper.PairMatchedMean
import VolumePaper.PairSharpLoss
import VolumePaper.MatchedComplement

namespace VolumePaper.PairSharp
open VolumePaper.Model Finset
noncomputable section

/-- The common offset for the selected-pair family. -/
def pairOffset (n : ℕ) (t : ℝ) : ℝ := ((n:ℝ)-4)/(1+t)

theorem sharp_formula {n : ℕ} (hn : 0<n) {t : ℝ} (ht : 0<t) :
    F n t = (2*t+4/n)/(t^2+4*t/n+3/(n:ℝ)^2) := by
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  unfold F
  field_simp

private theorem selection_classified_of_residual {n : ℕ} (hn : 4≤n) {t : ℝ} (ht : 0<t)
    (U : RMat n 2) (hU : Parseval U) (R : Finset (Fin n) → ℝ)
    (hR : ∀ I, I.card=2 → R I=pairOffset n t+ridgeCost U I t) :
    (∀ I : Finset (Fin n), I.card=2 → pairOffset n t+F n t ≤ R I) ↔ TriangularRows U := by
  constructor
  · intro h
    apply classified_rows (by omega) ht U hU
    intro i j hij
    have hc : ({i,j} : Finset (Fin n)).card=2 := by simp [hij]
    have hx := h {i,j} hc
    rw [hR _ hc,ridge_pair U i j hij] at hx
    linarith
  · intro h I hi
    rw [hR _ hi]
    obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hi
    rw [ridge_pair _ i j hij]
    linarith [triangular_guarantee (by omega) ht U h i j]

/-- All the finite-contrast conclusions of the two-level pair theorem.
Both spectra use the very same two exceptional spectral coordinates.
The final two fields classify actual orthogonal orientations of each spectrum. -/
structure PairLaws {n : ℕ} (e : Fin 2 ↪ Fin n) (t : ℝ) : Prop where
  omit_mean : y (matchedSpectrum e t) (n-2)=Y n t
  pick_mean : y (complementSpectrum e t) 2=pairOffset n t+Y n t
  omit_bounds : F (3*(n/3)) t ≤ x (matchedSpectrum e t) (n-2) ∧
    x (matchedSpectrum e t) (n-2) ≤ F n t
  pick_bounds : F (3*(n/3)) t ≤ x (complementSpectrum e t) 2-pairOffset n t ∧
    x (complementSpectrum e t) 2-pairOffset n t ≤ F n t
  omit_sharp : x (matchedSpectrum e t) (n-2)=F n t ↔ 3 ∣ n
  pick_sharp : x (complementSpectrum e t) 2=pairOffset n t+F n t ↔ 3 ∣ n
  omit_maximizers : ∀ (O : Square n), Orthogonal O →
    ((∀ I : Finset (Fin n), I.card=n-2 → F n t ≤ residual (orientation (matchedSpectrum e t) O) I) ↔
      TriangularRows (O.submatrix id e))
  pick_maximizers : ∀ (O : Square n), Orthogonal O →
    ((∀ I : Finset (Fin n), I.card=2 →
      pairOffset n t+F n t ≤ residual (orientation (complementSpectrum e t) O) I) ↔
      TriangularRows (O.submatrix id e))

theorem pair_laws {n : ℕ} (hn : 4≤n) (e : Fin 2 ↪ Fin n) {t : ℝ} (ht : 0<t) :
    PairLaws e t := by
  have hcomp : x (complementSpectrum e t) 2=pairOffset n t+ridgeMaximum n 2 t :=
    complement_numerator e hn ht
  have homit := omission_bounds hn e ht
  have hcommon : x (matchedSpectrum e t) (n-2)=ridgeMaximum n 2 t :=
    matched_numerator e (by omega) ht
  refine ⟨omission_mean hn e ht,selection_mean_complement hn e ht,homit,?_,
    omission_eq_iff_three_dvd (by omega) e ht,?_,?_,?_⟩
  · rw [hcomp,add_sub_cancel_left,← hcommon]
    exact homit
  · rw [hcomp,add_right_inj,maximum_eq_iff_three_dvd (by omega) ht]
  · intro O hO
    exact omission_orientation_classified hn e O hO ht
  · intro O hO
    apply selection_classified_of_residual hn ht _ (compressed_orthogonal_parseval e O hO)
    intro I hI
    exact complement_residual e O hO ht I hI

/-- The two normalized finite-contrast deficits immediately following the
two-level theorem, with the appropriate mean in each denominator. -/
theorem relative_losses {n : ℕ} (hn : 4≤n) (hd : 3 ∣ n) (e : Fin 2 ↪ Fin n)
    {t : ℝ} (ht : 0<t) :
    let gap := ((n:ℝ)-3)/(((n:ℝ)-1)*(n*t+1)*(n*t+3))
    (1-x (matchedSpectrum e t) (n-2)/y (matchedSpectrum e t) (n-2)=gap) ∧
    (1-x (complementSpectrum e t) 2/y (complementSpectrum e t) 2=
      Y n t/(Y n t+pairOffset n t)*gap) := by
  let L := pair_laws hn e ht
  dsimp only
  rw [L.omit_mean,L.pick_mean,L.omit_sharp.mpr hd,L.pick_sharp.mpr hd]
  have hn' : (4:ℝ)≤n := by exact_mod_cast hn
  have hoff : 0≤pairOffset n t := div_nonneg (sub_nonneg.mpr hn') (by positivity)
  exact ⟨sharp_loss_scalar hn ht,shifted_loss hn ht hoff⟩

end
end VolumePaper.PairSharp
