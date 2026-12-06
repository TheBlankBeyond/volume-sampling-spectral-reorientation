import VolumePaper.MultiEndPrefixTraceFloor
import VolumePaper.PairEndOriginalFour
import VolumePaper.PairEndFiveSpectralBox

namespace VolumePaper.PairEnd.FiveSpectral
open Finset VolumePaper.Model
open scoped BigOperators
noncomputable section

def fourMean (a b c d : ℝ) : ℝ :=
  3*(a*b*c+a*b*d+a*c*d+b*c*d)/(a*b+a*c+a*d+b*c+b*d+c*d)

theorem fourMean_mono_first {a A b c d : ℝ}
    (a0 : 0≤a) (aA : a≤A) (b0 : 0≤b) (c0 : 0≤c) (d0 : 0≤d)
    (den : 0<a*b+a*c+a*d+b*c+b*d+c*d) :
    fourMean a b c d≤fourMean A b c d := by
  have AS : 0<A*b+A*c+A*d+b*c+b*d+c*d := by
    have H := mul_nonneg (sub_nonneg.mpr aA) (show 0≤b+c+d by positivity)
    nlinarith only [den,H]
  unfold fourMean
  rw [div_le_div_iff₀ den AS]
  have H := mul_nonneg (sub_nonneg.mpr aA)
    (show 0≤(b*c)^2+(b*d)^2+(c*d)^2+b*c*d*(b+c+d) by positivity)
  nlinarith only [H]

theorem fourMean_perm₁ (a b c d : ℝ) : fourMean a b c d=fourMean b a c d := by
  unfold fourMean
  congr 1 <;> ring

theorem fourMean_perm₂ (a b c d : ℝ) : fourMean a b c d=fourMean c b a d := by
  unfold fourMean
  congr 1 <;> ring

theorem fourMean_perm₃ (a b c d : ℝ) : fourMean a b c d=fourMean d b c a := by
  unfold fourMean
  congr 1 <;> ring

theorem fourMean_mono {a b c d A B C D : ℝ}
    (a0 : 0<a) (b0 : 0<b) (c0 : 0≤c) (d0 : 0≤d)
    (aA : a≤A) (bB : b≤B) (cC : c≤C) (dD : d≤D) :
    fourMean a b c d≤fourMean A B C D := by
  have A0 := a0.trans_le aA
  have B0 := b0.trans_le bB
  have C0 := c0.trans cC
  calc
    _ ≤ fourMean A b c d := fourMean_mono_first a0.le aA b0.le c0 d0 (by positivity)
    _ ≤ fourMean A B c d := by
      rw [fourMean_perm₁ A b,fourMean_perm₁ A B]
      exact fourMean_mono_first b0.le bB A0.le c0 d0 (by positivity)
    _ ≤ fourMean A B C d := by
      rw [fourMean_perm₂ A B c,fourMean_perm₂ A B C]
      exact fourMean_mono_first c0 cC B0.le A0.le d0 (by positivity)
    _ ≤ _ := by
      rw [fourMean_perm₃ A B C d,fourMean_perm₃ A B C D]
      exact fourMean_mono_first d0 dD B0.le C0 A0.le (by positivity)

def prefixFour (v : Fin 5→ℝ) : Fin 4→ℝ :=
  fun i => v (i.castAdd 1)

theorem four_prefix_mean (v : Fin 5→ℝ) :
    y (prefixFour v) 2=fourMean (v 0) (v 1) (v 2) (v 3) := by
  rw [original_four_mean]
  unfold fourMean PriceOfChoosingTwo.classicalY PriceOfChoosingTwo.spectrumE2 PriceOfChoosingTwo.spectrumE3
  congr 1 <;> change _ = _ <;> ring

theorem four_prefix_box (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    {a b c d f : ℝ} (a0 : 0<a) (b0 : 0<b) (c0 : 0≤c) (d0 : 0≤d)
    (av : a≤v 0) (bv : b≤v 1) (cv : c≤v 2) (dv : d≤v 3) (fv : f≤v 4) :
    f+((872677:ℝ)/1000000)*fourMean a b c d≤x v 2 := by
  have s : (872677:ℝ)/1000000<(3+Real.sqrt 5)/6 := by
    have z : (2236062:ℝ)/1000000<Real.sqrt 5 :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith only [z]
  let w := prefixFour v
  have wp (i : Fin 4) : 0<w i := vp _
  have y0 : 0<y w 2 := universal_y_positive (by decide) w wp
  have four := (lt_div_iff₀ y0).mp (unrestricted_four_strict w wp)
  have mean := fourMean_mono a0 b0 c0 d0 av bv cv dv
  rw [←four_prefix_mean] at mean
  have keep := MultiEnd.prefix_subgame_trace_floor (n:=5) (r:=4) (a:=1) (k:=2)
    (by decide) rfl finSumFinEquiv v vp (v 4) (vp 4)
      (fun i=>ord (show i≤4 from Fin.le_last i))
  simp only [finSumFinEquiv_apply_left,Nat.cast_one,one_mul] at keep
  change x w 2+v 4≤_ at keep
  have m := (mul_le_mul_of_nonneg_left mean (by norm_num : (0:ℝ)≤872677/1000000)).trans
    (mul_le_mul_of_nonneg_right s.le y0.le)
  linarith only [four,m,fv,keep]

#print axioms four_prefix_box
end
end VolumePaper.PairEnd.FiveSpectral
