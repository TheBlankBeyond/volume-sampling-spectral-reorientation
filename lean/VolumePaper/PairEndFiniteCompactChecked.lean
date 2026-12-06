import VolumePaper.PairEndFiniteCompactSorted
import VolumePaper.PairEndFiniteCompactGroups

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model
noncomputable section

private theorem undo_surrogate (b q u U T : ℝ) (bp : 0<b) (qp : 0≤q) (qh : q≤1)
    (up : 0≤u) (uU : u≤U) (h : T*((b+U)/(b+u))≤2*(b+q*U)/(b+q)) :
    T≤2*(b+q*u)/(b+q) := by
  have d := add_pos_of_pos_of_nonneg bp up
  have d' := add_pos_of_pos_of_nonneg bp qp
  have pos : 0<(b+U)/(b+u) := div_pos (by linarith) d
  apply (mul_le_mul_iff_left₀ pos).mp
  apply h.trans
  rw [div_mul_div_comm,div_le_div_iff₀ d' (mul_pos d' d)]
  nlinarith only [mul_nonneg d'.le (mul_nonneg bp.le (mul_nonneg (sub_nonneg.mpr qh) (sub_nonneg.mpr uU)))]

theorem finite_checked_pair {m d : ℕ} (d2 : 2≤d) (size : m≤d) (round : roundedTailCount (m+2)≤d+2)
    (v : Fin (2+(m+2))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (B : Box) (dm : boxDomain B) (inx : inside B (spectralPoint v)) (mark : Mark) (notEmpty : mark≠.empty)
    (ok : pass (d+2) B mark=true) (T : ℝ) (tp : 0≤T)
    (low : realUnit (bounds B).low≤elementary (spectralTail v) 2)
    (xUpper : elementary (spectralTail v) 2≤finiteU d (spectralPoint v).a (spectralPoint v).j)
    (surLo : realUnit (moments (d+2) B).lower≤finiteU d (spectralPoint v).a (spectralPoint v).j)
    (surCap : finiteU d (spectralPoint v).a (spectralPoint v).j≤1)
    (aCap : T≤realUnit (blockBounds (d+2) B).absolute)
    (rCap : T*(((spectralPoint v).b+finiteU d (spectralPoint v).a (spectralPoint v).j)/
      ((spectralPoint v).b+elementary (spectralTail v) 2))≤realUnit (blockBounds (d+2) B).relative) :
    T≤x v 2 := by
  let p := spectralPoint v
  let X := x v 2
  let u := elementary (spectralTail v) 2
  let U := finiteU d p.a p.j
  let rel := (blockBounds (d+2) B).relative
  let abs := (blockBounds (d+2) B).absolute
  obtain ⟨bb,hp,h1,Ap,_,Jp,_,f⟩ := physical_spectral_point_domain v vp ord mass
  have phys := normalized_spectrum_lower_merits v vp ord mass
  obtain ⟨up,_,_,_,_⟩ := physical_spectral_point_moments v vp ord mass
  have a1 : p.a≤1 := by linarith only [f.2.2,Jp]
  have uU : u≤U := xUpper
  have U1 : U≤1 := surCap
  have ul : realUnit (moments (d+2) B).lower≤U := surLo
  have u1 := uU.trans U1
  change 0<p.b at bb
  change 0<p.h at hp
  change p.h≤1 at h1
  change T*((p.b+U)/(p.b+u))≤realUnit rel at rCap
  change T≤realUnit abs at aCap
  have rc : T≤realUnit rel := by
    apply le_trans _ rCap
    conv_lhs => rw [←mul_one T]
    exact mul_le_mul_of_nonneg_left ((one_le_div (by positivity : 0<p.b+u)).mpr (by linarith)) tp
  have mc : T≤realUnit (min rel abs) := by rw [realUnit_min];exact le_min rc aCap
  cases mark with
  | empty => contradiction
  | four => simp [pass] at ok
  | prefix3 =>
    exact mc.trans ((realUnit_mono (of_decide_eq_true ok)).trans ((prefix_box_merit B p dm inx).trans phys.prefixLower))
  | soules =>
    exact mc.trans ((realUnit_mono (of_decide_eq_true ok)).trans ((soules_box_merit B p dm inx f hp.le h1 a1).trans phys.binary))
  | deleteAbs =>
    exact aCap.trans ((realUnit_mono (of_decide_eq_true ok)).trans ((box_delete_witness B p inx dm _ u low u1).trans phys.deletion))
  | deleteRel =>
    have sur := rCap.trans ((realUnit_mono (of_decide_eq_true ok)).trans (box_delete_witness B p inx dm _ U ul U1))
    have H := undo_surrogate p.b 1 u U T bb zero_le_one le_rfl up uU (by simpa using sur)
    exact (by simpa only [one_mul] using H : T≤2*(p.b+u)/(p.b+1)).trans phys.deletion
  | symmetric k =>
    have ss := Bool.and_eq_true_iff.mp ok
    obtain ⟨rep,cross⟩ := of_decide_eq_true ss.2
    exact mc.trans (finite_grouped_box (d+2) (by omega) (by omega) round v vp ord mass B dm inx f hp k _ _ rfl ss.1 rep (Or.inl cross))
  | determinant k =>
    obtain ⟨ss,hi⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨ss,lo⟩ := Bool.and_eq_true_iff.mp ss
    obtain ⟨cube,rg⟩ := Bool.and_eq_true_iff.mp ss
    obtain ⟨rep,guard⟩ := of_decide_eq_true rg
    exact mc.trans (finite_grouped_box (d+2) (by omega) (by omega) round v vp ord mass B dm inx f hp k _ _ rfl cube rep (Or.inr ⟨guard,lo,hi⟩))
  | tiltAbs i =>
    obtain ⟨i0,i1,miss,pay⟩ := of_decide_eq_true ok
    obtain ⟨θ0,θ1,px,mx⟩ := box_tilt_witness B p inx dm f hp h1 _ i u low u1 i0 i1
    exact (le_min (aCap.trans ((realUnit_mono pay).trans px)) (aCap.trans ((realUnit_mono miss).trans mx))).trans
      (phys.tilt _ θ0 θ1)
  | tiltRel i =>
    obtain ⟨i0,i1,miss,pay⟩ := of_decide_eq_true ok
    obtain ⟨θ0,θ1,px,mx⟩ := box_tilt_witness B p inx dm f hp h1 _ i U ul U1 i0 i1
    let θ := (i:ℝ)/40
    let q := 1-θ+θ*p.h
    have qp : 0≤q := add_nonneg (sub_nonneg.mpr θ1) (mul_nonneg θ0 hp.le)
    have θp : 0≤θ := θ0
    have qh : q≤1 := by dsimp only [q];nlinarith only [mul_nonneg θp (sub_nonneg.mpr h1)]
    have H := undo_surrogate p.b q u U T bb qp qh up uU (rCap.trans ((realUnit_mono pay).trans px))
    exact (le_min H (rc.trans ((realUnit_mono miss).trans mx))).trans (phys.tilt θ θ0 θ1)

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact

