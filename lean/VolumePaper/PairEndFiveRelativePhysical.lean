import VolumePaper.PairEndFiveBasicCertificates
import VolumePaper.PairEndFiveRelativeTilt

namespace VolumePaper.PairEnd.FiveSpectral
open VolumePaper.Model
noncomputable section

theorem relative_correction_bound {b c h H t u : ℝ}
    (bp : 0<b) (bc : b≤c) (h0 : 0≤h) (hH : h≤H) (t0 : 0≤t) (tu : t≤u) :
    let L := h*(1+t/c)/(1+c)
    let M := H*(1+u/b)/(1+b)
    (1+2*M/3)/(1+M)≤(1+2*L/3)/(1+L) := by
  let L := h*(1+t/c)/(1+c)
  let M := H*(1+u/b)/(1+b)
  have cp := bp.trans_le bc
  have u0 := t0.trans tu
  have H0 := h0.trans hH
  have d : L≤M := by
    have s : t/c≤u/b :=
      (div_le_div_of_nonneg_left t0 bp bc).trans (div_le_div_of_nonneg_right tu bp.le)
    have p : h*(1+t/c)≤H*(1+u/b) :=
      mul_le_mul hH (add_le_add_right s 1) (by positivity) H0
    exact (div_le_div_of_nonneg_right p (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add_right bc 1))
  have L0 : 0≤L := by dsimp [L]; positivity
  have M0 : 0≤M := L0.trans d
  change (1+2*M/3)/(1+M)≤(1+2*L/3)/(1+L)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [d]

theorem deletion_relative_closed (B : Box) (third : Bool)
    (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : v 2+v 3+v 4=1)
    (h0 : 0≤B.h.lo) (fit : fits B v) {α : ℝ} (α0 : 0≤α)
    (test : let c : ℝ := q B.b.hi
            let L := (q B.h.lo:ℝ)*(1+lowerMoment B third/c)/(1+c)
            3*α*((1+2*L/3)/(1+L))≤2) :
    α*y v 2≤x v 2 := by
  let b := v 1
  let U := (moments B third).1
  let u := threeTailU (v 2) (v 3) (v 4)
  let L := (v 1/v 0)*(1+u/b)/(1+b)
  have bp : 0<b := vp 1
  obtain ⟨t0,tu,uU,_,_,_⟩ := analytic_target_envelopes B third v vp ord mass h0 fit
  have u0 : 0≤u := t0.trans tu
  have U0 : 0≤U := u0.trans uU
  have hbox : 0≤(q B.h.lo:ℝ) := by
    simp only [q,Rat.cast_div,Rat.cast_intCast]
    have z : 0≤(B.h.lo:ℝ) := by exact_mod_cast h0
    exact div_nonneg z (by norm_num [S])
  have corr := relative_correction_bound bp (rationalEndpoints _ _ fit.1).2 hbox
    (rationalEndpoints _ _ fit.2.1).1 t0 tu
  change (1+2*L/3)/(1+L)≤_ at corr
  have H := (mul_le_mul_of_nonneg_left corr (by positivity : 0≤3*α)).trans test
  have rel := five_relative_physical v vp mass uU
  change y v 2*((b+U)/(b+u))≤(3*(b+U)/(1+b))*((1+2*L/3)/(1+L)) at rel
  have target := mul_le_mul_of_nonneg_left rel α0
  have mult := mul_le_mul_of_nonneg_left H (by positivity : 0≤(b+U)/(1+b))
  have Q : α*y v 2*((b+U)/(b+u))≤2*(b+1*U)/(b+1) := by
    calc
      _ ≤ α*((3*(b+U)/(1+b))*((1+2*L/3)/(1+L))) := by simpa only [mul_assoc] using target
      _ = (b+U)/(1+b)*(3*α*((1+2*L/3)/(1+L))) := by ring
      _ ≤ (b+U)/(1+b)*2 := mult
      _ = _ := by rw [add_comm (1:ℝ) b];ring
  have p := undo_five_surrogate b 1 u U (α*y v 2) bp zero_le_one le_rfl u0 uU Q
  have eq := (DirectCover.normalized_spectrum_lower_merits (m:=1) v vp ord (tail_sum_eq v mass)).deletion
  rw [tail_moment_eq] at eq
  simp only [one_mul] at p
  exact p.trans eq

theorem tilt_relative_closed (B : Box) (third : Bool)
    (v : Fin 5→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : v 2+v 3+v 4=1)
    (h0 : 0≤B.h.lo) (fit : fits B v) {θ α : ℝ} (θ0 : 0≤θ) (θ1 : θ≤1)
    (α0 : 0≤α) (bp : 0<(q B.b.lo:ℝ)) (H1 : (q B.h.hi:ℝ)≤1)
    (lost : α*relativeMean B third≤(q B.b.lo:ℝ)/(θ+(1-θ)*(q B.h.hi:ℝ))+
      max 0 (1-(q B.a.hi:ℝ)-(q B.j.hi:ℝ)))
    (test :
      let a : ℝ := q B.b.lo
      let c : ℝ := q B.b.hi
      let U := (moments B third).1
      let H := 1-θ+θ*(q B.h.hi:ℝ)
      let L := (q B.h.lo:ℝ)*(1+lowerMoment B third/c)/(1+c)
      3*α*((1+2*L/3)/(1+L))≤
        2*(1+(1-H)*(1-U)*min (a/((a+H)*(a+U))) (c/((c+H)*(c+U))))) :
    α*y v 2≤x v 2 := by
  let p := DirectCover.spectralPoint (m:=1) v
  let b := v 1
  let a : ℝ := q B.b.lo
  let c : ℝ := q B.b.hi
  let U := (moments B third).1
  let u := threeTailU (v 2) (v 3) (v 4)
  let Q := 1-θ+θ*(v 1/v 0)
  let H := 1-θ+θ*(q B.h.hi:ℝ)
  let L := (q B.h.lo:ℝ)*(1+lowerMoment B third/c)/(1+c)
  let A := (1+2*L/3)/(1+L)
  have ab := (rationalEndpoints _ _ fit.1).1
  have bc := (rationalEndpoints _ _ fit.1).2
  have hH := (rationalEndpoints _ _ fit.2.1).2
  have hpos : 0<v 1/v 0 := div_pos (vp 1) (vp 0)
  have H0 : 0<(q B.h.hi:ℝ) := hpos.trans_le hH
  have q0 : 0≤Q := add_nonneg (sub_nonneg.mpr θ1) (mul_nonneg θ0 hpos.le)
  have qH : Q≤H := add_le_add_right (mul_le_mul_of_nonneg_left hH θ0) _
  have Hle : H≤1 := by dsimp [H]; nlinarith only [mul_nonneg θ0 (sub_nonneg.mpr H1)]
  obtain ⟨_,_,uU,U1,_,rel⟩ := analytic_target_envelopes B third v vp ord mass h0 fit
  have u0 : 0≤u := by
    unfold u threeTailU
    exact add_nonneg (add_nonneg (mul_nonneg (vp 2).le (vp 3).le)
      (mul_nonneg (vp 2).le (vp 4).le)) (mul_nonneg (vp 3).le (vp 4).le)
  have U0 : 0≤U := u0.trans uU
  have bpv : 0<b := vp 1
  have cp : 0<c := bpv.trans_le bc
  have hbox : 0≤(q B.h.lo:ℝ) := by
    simp only [q,Rat.cast_div,Rat.cast_intCast]
    have z : 0≤(B.h.lo:ℝ) := by exact_mod_cast h0
    exact div_nonneg z (by norm_num [S])
  have hl : 0≤L := by
    have lo : 0≤lowerMoment B third := (le_max_left _ _).trans (le_max_left _ _)
    dsimp [L]
    positivity
  have A0 : 0≤A := by dsimp [A]; positivity
  have rp : (b+U)/(1+b)≤(c+U)/(1+c) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr bc) (sub_nonneg.mpr U1)]
  have cast : relativeMean B third=3*((c+U)/(1+c))*A := by
    unfold relativeMean finiteRelativeCap
    change (3*(c+U)/(1+c))*A=3*((c+U)/(1+c))*A
    ring
  -- The relative comparison is used twice: the cross gain cancels the
  -- actual head prefactor and the second term uses the whole cap.
  have native := five_relative_physical v vp mass uU
  have rise := test.trans (mul_le_mul_of_nonneg_left
    (relative_gain_mono bp ab bc q0 qH Hle U0 U1) (by norm_num))
  have S5 := tail_sum_eq v mass
  have eq := (DirectCover.normalized_spectrum_lower_merits (m:=1) v vp ord S5).tilt θ θ0 θ1
  rw [tail_moment_eq] at eq
  have pay : min (2*(b+Q*u)/(b+Q)) (b/(θ+(1-θ)*(v 1/v 0))+(1-v 2-v 3))≤x v 2 := eq
  have den : 0<θ+(1-θ)*(v 1/v 0) := by
    rcases eq_or_lt_of_le θ0 with h|h
    · rw [←h]; simpa using hpos
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg (sub_nonneg.mpr θ1) hpos.le)
  have lostLower : (q B.b.lo:ℝ)/(θ+(1-θ)*(q B.h.hi:ℝ))+
      max 0 (1-(q B.a.hi:ℝ)-(q B.j.hi:ℝ))≤b/(θ+(1-θ)*(v 1/v 0))+(1-v 2-v 3) := by
    apply add_le_add
    · exact (div_le_div_of_nonneg_left bp.le den
        (add_le_add_right (mul_le_mul_of_nonneg_left hH (sub_nonneg.mpr θ1)) _)).trans
        (div_le_div_of_nonneg_right ab den.le)
    · exact max_le (by linarith only [mass,vp 4])
        (by linarith only [(rationalEndpoints _ _ fit.2.2.1).2,(rationalEndpoints _ _ fit.2.2.2.1).2])
  have yc : (y v 2)*((b+U)/(b+u))≤3*((b+U)/(1+b))*A :=
    native.trans (by
      let L' := (v 1/v 0)*(1+u/b)/(1+b)
      have L0 : 0≤L' := by dsimp only [L']; positivity
      have d : L≤L' := by
        have z0 : 0≤lowerMoment B third := (le_max_left _ _).trans (le_max_left _ _)
        have zu := (analytic_target_envelopes B third v vp ord mass h0 fit).2.1
        have zd : lowerMoment B third/c≤u/b :=
          (div_le_div_of_nonneg_right zu (vp 1).le).trans'
            (div_le_div_of_nonneg_left z0 (vp 1) bc)
        have top : (q B.h.lo:ℝ)*(1+lowerMoment B third/c)≤(v 1/v 0)*(1+u/b) := by
          apply mul_le_mul (rationalEndpoints _ _ fit.2.1).1 (add_le_add_right zd 1)
          · positivity
          · exact hpos.le
        exact (div_le_div_of_nonneg_right top (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (add_le_add_right bc 1))
      unfold finiteRelativeCap
      change (3*(b+U)/(1+b))*((1+2*L'/3)/(1+L'))≤3*((b+U)/(1+b))*A
      rw [mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold A
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [d])
  exact relative_choice_lower (vp 1) q0 (qH.trans Hle) u0 uU α0
    (universal_y_positive (by decide) v vp).le yc rise
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rp
      (by norm_num : (0:ℝ)≤3)) A0) α0).trans ((cast ▸ lost).trans lostLower)) pay

#print axioms tilt_relative_closed
end
end VolumePaper.PairEnd.FiveSpectral
