import VolumePaper.PairEndFiniteCompactLeaf

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model
noncomputable section

theorem clip_spectrum {m d : ℕ} (size : m≤d) (v : Fin (2+(m+2))→ℝ)
    (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (B : Box) (inx : inside B (spectralPoint v)) :
    inside (clipBox (d+2) B) (spectralPoint v) := by
  let p := spectralPoint v
  let c := clip B
  obtain ⟨_,_,_,ap,_,jp,_,f⟩ := physical_spectral_point_domain v vp ord mass
  have old := clip_contains inx f
  have top i : spectralTail v i≤p.a := ord (by change 2≤2+i.val;omega)
  have sumLE := sum_le_sum (s:=univ) (fun i _ => top i)
  rw [mass,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at sumLE
  have big : (1:ℝ)≤((d+2:ℕ):ℝ)*p.a := sumLE.trans (mul_le_mul_of_nonneg_right
    (show ((m+2:ℕ):ℝ)≤((d+2:ℕ):ℝ) by exact_mod_cast (show m+2≤d+2 by omega)) ap)
  have aCap := (rounded_divisor_lower S (y:=d+2) (by omega)).trans
    (show realUnit S/((d+2:ℕ):ℝ)≤p.a by rw [realUnit_scale];exact (div_le_iff₀ (by positivity)).mpr (by linarith only [big]))
  have tail i : spectralTail v (Fin.succ i)≤p.j := ord (by change 2+1 ≤ 2+(i.val+1);omega)
  have jr := sum_le_sum (s:=univ) (fun i _ => tail i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at jr
  have rest := Fin.sum_univ_succ (spectralTail v)
  rw [mass] at rest
  change 1=p.a+_ at rest
  have step := jr.trans (mul_le_mul_of_nonneg_right
    (show ((m+1:ℕ):ℝ)≤((d+1:ℕ):ℝ) by exact_mod_cast (show m+1≤d+1 by omega)) jp)
  have jCap := (rounded_divisor_lower (S-c.a1) (y:=d+1) (by omega)).trans (show realUnit (S-c.a1)/((d+1:ℕ):ℝ)≤p.j by
    rw [realUnit_sub,realUnit_scale]
    apply (div_le_iff₀ (by positivity)).mpr
    have high : p.a≤realUnit c.a1 := (enclosed_real old.2.2.1).2
    linarith only [high,step,rest])
  have al : (((S/((d+2:ℕ):ℤ)):ℤ):ℝ)≤(S:ℝ)*p.a := by
    apply le_trans ((div_le_iff₀ fixedScale_pos).mp aCap);rw [mul_comm]
  have jl : ((((S-c.a1)/((d+1:ℕ):ℤ)):ℤ):ℝ)≤(S:ℝ)*p.j := by
    apply le_trans ((div_le_iff₀ fixedScale_pos).mp jCap);rw [mul_comm]
  refine ⟨old.1,old.2.1,⟨?_,old.2.2.1.2⟩,⟨?_,old.2.2.2.2⟩⟩
  · change (↑(max c.a0 (S/((d+2:ℕ):ℤ))):ℝ)≤_
    rw [Int.cast_max];exact max_le old.2.2.1.1 al
  · change (↑(max c.j0 ((S-c.a1)/(((d+2:ℕ):ℤ)-1))):ℝ)≤_
    rw [show ((d+2:ℕ):ℤ)-1=((d+1:ℕ):ℤ) by push_cast;ring,Int.cast_max]
    exact max_le old.2.2.2.1 jl

theorem clip_box_domain (N : ℕ) {B : Box} (dm : boxDomain B) : boxDomain (clipBox N B) := by
  have base := (clip_domain dm).1
  dsimp [boxDomain,clipBox] at *
  omega

theorem checked_finite_tree {m d : ℕ} (d2 : 2≤d) (size : m≤d) (round : roundedTailCount (m+2)≤d+2)
    (v : Fin (2+(m+2))→ℝ) (vp : ∀i,0<v i) (ord : Antitone v) (mass : ∑i,spectralTail v i=1)
    (tree : Tree) (B : Box) (ok : check (d+2) tree B=true) (dm : boxDomain B)
    (inx : inside B (spectralPoint v)) : 7/9+2/(9*((d+2:ℕ):ℝ))<rho v 2 := by
  induction tree generalizing B with
  | leaf k =>
    have box := clip_spectrum size v vp ord mass B inx
    obtain ⟨guard,yes⟩ := Bool.and_eq_true_iff.mp ok
    have ne : k≠.empty := by
      rintro rfl
      obtain ha|hj := of_decide_eq_true (show decide ((clipBox (d+2) B).a1<(clipBox (d+2) B).a0 ∨
        (clipBox (d+2) B).j1<(clipBox (d+2) B).j0)=true from yes)
      · exact (not_lt_of_ge (show (clipBox (d+2) B).a0≤(clipBox (d+2) B).a1 by exact_mod_cast box.2.2.1.1.trans box.2.2.1.2)) ha
      · exact (not_lt_of_ge (show (clipBox (d+2) B).j0≤(clipBox (d+2) B).j1 by exact_mod_cast box.2.2.2.1.trans box.2.2.2.2)) hj
    apply finite_leaf_ratio d2 size round v vp ord mass _ (clip_box_domain _ dm) box k ne yes
    simpa only [beq_eq_false_iff_ne.mpr ne, Bool.false_or,decide_eq_true_eq] using guard
  | branch ax l r il ir =>
    obtain ⟨ol,orr⟩ := Bool.and_eq_true_iff.mp ok
    have box := clip_spectrum size v vp ord mass B inx
    obtain hl|hr := child_contains (clipBox (d+2) B) ax (spectralPoint v) box
    · exact il _ ol (child_domain (clip_box_domain _ dm) _ _ box) hl
    · exact ir _ orr (child_domain (clip_box_domain _ dm) _ _ box) hr

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact

