import VolumePaper.PairEndFiveBasicCertificates
import VolumePaper.PairEndFiveFour

namespace VolumePaper.PairEnd.FiveSpectral
open VolumePaper.Model
noncomputable section

def prefixRat (b H a : ℚ) : ℚ := 1-a+3*b*a/(b+a*(1+H))

def prefixCheck (B : Box) (K : ℤ) : Bool :=
  decide (0<q B.b.lo ∧ 0≤q B.a.lo ∧
    q K≤min (prefixRat (q B.b.lo) (q B.h.hi) (q B.a.lo))
      (prefixRat (q B.b.lo) (q B.h.hi) (q B.a.hi)))

theorem prefixCheck_sound (B : Box) (K : ℤ) (cert : prefixCheck B K=true)
    (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : v 2+v 3+v 4=1) (fit : fits B v) :
    (q K:ℝ)≤x v 2 := by
  obtain ⟨bp,ap,ok⟩ := of_decide_eq_true cert
  obtain ⟨a0,a1⟩ := rationalEndpoints _ _ fit.2.2.1
  have lc : (q K:ℝ)≤((min (prefixRat (q B.b.lo) (q B.h.hi) (q B.a.lo))
      (prefixRat (q B.b.lo) (q B.h.hi) (q B.a.hi)):ℚ):ℝ) := by exact_mod_cast ok
  rw [Rat.cast_min] at lc
  simp only [prefixRat,Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,
    Rat.cast_one,Rat.cast_ofNat] at lc
  exact lc.trans (physical_prefix_box v vp ord mass (by exact_mod_cast bp)
    (rationalEndpoints _ _ fit.1).1 (rationalEndpoints _ _ fit.2.1).2
    (by exact_mod_cast ap) a0 a1)

def fourMeanRat (a b c d : ℚ) : ℚ :=
  3*(a*b*c+a*b*d+a*c*d+b*c*d)/(a*b+a*c+a*d+b*c+b*d+c*d)

def fourCheck (B : Box) (K : ℤ) : Bool :=
  decide (0<q B.b.lo ∧ 0<q B.h.hi ∧ 0≤q B.a.lo ∧ 0≤q B.j.lo ∧
    q K≤q B.f.lo+(872677/1000000)*fourMeanRat (q B.b.lo/q B.h.hi) (q B.b.lo)
      (q B.a.lo) (q B.j.lo))

theorem fourCheck_sound (B : Box) (K : ℤ) (cert : fourCheck B K=true)
    (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (fit : fits B v) :
    (q K:ℝ)≤x v 2 := by
  obtain ⟨bp,hp,a0,j0,ok⟩ := of_decide_eq_true cert
  have hp' : 0<(q B.h.hi:ℝ) := by exact_mod_cast hp
  have bp' : 0<(q B.b.lo:ℝ) := by exact_mod_cast bp
  have t1 := (rationalEndpoints _ _ fit.1).1
  have h1 := (rationalEndpoints _ _ fit.2.1).2
  have t0 : (q B.b.lo:ℝ)/(q B.h.hi:ℝ)≤v 0 :=
    (div_le_iff₀ hp').mpr (t1.trans (by simpa only [mul_comm] using (div_le_iff₀ (vp 0)).mp h1))
  have H := four_prefix_box v vp ord (div_pos bp' hp') bp'
    (show (0:ℝ)≤q B.a.lo by exact_mod_cast a0)
    (show (0:ℝ)≤q B.j.lo by exact_mod_cast j0)
    t0 t1 (rationalEndpoints _ _ fit.2.2.1).1 (rationalEndpoints _ _ fit.2.2.2.1).1
    (rationalEndpoints _ _ fit.2.2.2.2).1
  apply le_trans _ H
  have casts : (q K:ℝ)≤((q B.f.lo+(872677/1000000)*
      fourMeanRat (q B.b.lo/q B.h.hi) (q B.b.lo) (q B.a.lo) (q B.j.lo):ℚ):ℝ) := by
    exact_mod_cast ok
  simpa only [fourMeanRat,fourMean,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat] using casts

theorem analytic_ratio_strict (v : Fin 5→ℝ) (vp : ∀i,0<v i)
    {coeff : ℚ} {goal : ℝ} (lt : goal<coeff) {K : ℤ}
    (up : (coeff:ℝ)*y v 2≤(q K:ℝ)) (lo : (q K:ℝ)≤x v 2) :
    goal<rho v 2 := by
  have yp : 0<y v 2 := universal_y_positive (by decide) v vp
  exact (lt_div_iff₀ yp).mpr ((mul_lt_mul_of_pos_right lt yp).trans_le (up.trans lo))

#print axioms prefixCheck_sound
#print axioms fourCheck_sound
end
end VolumePaper.PairEnd.FiveSpectral
