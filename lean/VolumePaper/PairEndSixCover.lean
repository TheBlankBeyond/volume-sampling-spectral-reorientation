import VolumePaper.PairEndSixIntegerReplay
import VolumePaper.PairEndFastIntegerChecker
import VolumePaper.PairEndFiniteFiveTree
import VolumePaper.PairEndFiveSpectralSlabs
import VolumePaper.PairEndSixThinLast

namespace VolumePaper.PairEnd.SixExplicitCore
open VolumePaper.Model DirectCover DirectCover.FiniteCompact
noncomputable section

def toFive (B : FiveBox) : FiveSpectral.Box :=
  ⟨⟨B.base.b0,B.base.b1⟩,⟨B.base.h0,B.base.h1⟩,⟨B.base.a0,B.base.a1⟩,
   ⟨B.base.j0,B.base.j1⟩,⟨B.f0,B.f1⟩⟩

def useSix (B : FiveBox) (T : Matrix (Fin 3) (Fin 3) ℤ) (K : ℤ) : Bool :=
  let C := toFive B
  let L := lower C
  let q := FiveSpectral.q K
  decide (0≤FiveSpectral.q C.h.lo ∧ 0<FiveSpectral.q C.h.hi ∧
    (5/6+1/360000000)*sixMeanRat C≤q ∧
    (∀ j,0<columnSquareNorm T j) ∧ (∀ j k : Fin 3,j≠k → ∑ i,T i j*T i k=0) ∧
    (∀ i,0≤L i) ∧ integerSixSigns C T K)

theorem useSix_closed (B : FiveBox) (T : Matrix (Fin 3) (Fin 3) ℤ) (K : ℤ)
    (cert : useSix B T K=true) (v : Fin 6→ℝ) (vp : ∀ i,0<v i) (ord : Antitone v)
    (m : v 2+v 3+v 4+v 5=1) (fit : fits (toFive B) v) :
    (5:ℝ)/6<rho v 2 := by
  let C := toFive B
  obtain ⟨h0,h1,leK,N,R,L0,p⟩ := of_decide_eq_true cert
  have hh : 0<C.h.hi := by
    have hp : 0<(C.h.hi:ℚ) := by
      unfold FiveSpectral.q at h1
      exact (div_pos_iff.mp h1).resolve_right (fun h=>by norm_num [FiveSpectral.S] at h) |>.1
    exact_mod_cast hp
  have P := integerSixSigns_all C T K p
  have low := canceled_six_quotient_physical T N R (lower C)
    L0 v vp (lower_actual C v vp fit m h1) (FiveSpectral.q K)
      (fun i j ne=>integerSigns_sound C T K hh N R P i j ne)
  have y0 := universal_y_positive (by decide : 2<6) v vp
  have y1 := six_mean_le C v vp ord m fit h0
  have cast : (((5/6+1/360000000)*sixMeanRat C:ℚ):ℝ)≤(FiveSpectral.q K:ℝ) := by exact_mod_cast leK
  have hK : ((5:ℝ)/6+1/360000000)*(sixMeanRat C:ℝ)≤(FiveSpectral.q K:ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat] using cast
  apply (lt_div_iff₀ y0).mpr
  exact ((mul_lt_mul_of_pos_right (by norm_num : (5:ℝ)/6<5/6+1/360000000) y0).trans_le
    (mul_le_mul_of_nonneg_left y1 (by norm_num))).trans_le (hK.trans low)

inductive CoverTree
  | existing (leaf : FiveTree)
  | six (index : ℕ) (lower : ℤ)
  | thin
  | branch (ax : Option DirectCover.Axis) (left right : CoverTree)

def checkSix (decks : ℕ→Matrix (Fin 3) (Fin 3) ℤ) (B : FiveBox) : CoverTree→Bool
  | .existing leaf => integralFiveCheck 1 leaf B
  | .six i K => useSix (fiveClip 1 B) (decks i) K
  | .thin =>
    let C := (fiveClip 1 B)
    decide (1000*(S-C.base.a0-C.base.j0-C.f0)≤S)
  | .branch ax l r =>
      let C := fiveClip 1 B
      checkSix decks (fiveChild C ax true) l && checkSix decks (fiveChild C ax false) r

theorem checkSix_branch (decks : ℕ→Matrix (Fin 3) (Fin 3) ℤ) (B : FiveBox)
    (ax : Option DirectCover.Axis) (l r : CoverTree)
    (lc : checkSix decks (fiveChild (fiveClip 1 B) ax true) l=true)
    (rc : checkSix decks (fiveChild (fiveClip 1 B) ax false) r=true) :
    checkSix decks B (.branch ax l r)=true := Bool.and_eq_true_iff.mpr ⟨lc,rc⟩

theorem checkSix_at_eq (decks : ℕ→Matrix (Fin 3) (Fin 3) ℤ) (A B : FiveBox)
    (T : CoverTree) (h : A=B) (proof : checkSix decks A T=true) : checkSix decks B T=true := h ▸ proof

theorem checkSix_branch_bounds (decks : ℕ→Matrix (Fin 3) (Fin 3) ℤ) (B A C : FiveBox)
    (ax : Option DirectCover.Axis) (l r : CoverTree)
    (left : A=fiveChild (fiveClip 1 B) ax true) (right : C=fiveChild (fiveClip 1 B) ax false)
    (lc : checkSix decks A l=true) (rc : checkSix decks C r=true) :
    checkSix decks B (.branch ax l r)=true :=
  checkSix_branch decks B ax l r (checkSix_at_eq decks A _ l left lc)
    (checkSix_at_eq decks C _ r right rc)

theorem checkSix_sound (decks : ℕ→Matrix (Fin 3) (Fin 3) ℤ) (B : FiveBox)
    (T : CoverTree) (proof : checkSix decks B T=true)
    (five : ∀ w : Fin 5→ℝ,(∀i,0<w i) → fiveDirectConstant<rho w 2)
    (v : Fin 6→ℝ) (vp : ∀ i,0<v i) (ord : Antitone v) (mass : v 2+v 3+v 4+v 5=1)
    (dom : boxDomain B.base)
    (inx : fiveInside B (spectralPoint (m:=2) v) (spectralTail (m:=2) v 2)) :
    (5:ℝ)/6<rho v 2 := by
  have m : ∑i : Fin 4,spectralTail (m:=2) v i=1 := by
    rw [Fin.sum_univ_succ]
    change v 2+(∑i : Fin 3,v (i.natAdd 3))=1
    rw [Fin.sum_univ_three]
    change v 2+(v 3+v 4+v 5)=1
    linarith only [mass]
  induction T generalizing B with
  | existing T =>
    have f := integral_checked_five 1 (by decide) T B proof
    have h := checked_five_tree (r:=1) (d:=1) le_rfl le_rfl (by decide) v vp ord m T B f dom inx
    norm_num at h
    exact h
  | six i K =>
    have good := five_clip_physical (d:=1) (r:=1) le_rfl v vp ord m B inx
    exact useSix_closed _ (decks i) K proof v vp ord mass
      ⟨good.1.1,good.1.2.1,good.1.2.2.1,good.1.2.2.2,good.2⟩
  | thin =>
    have box := five_clip_physical (d:=1) (r:=1) le_rfl v vp ord m B inx
    let C := fiveClip 1 B
    have h : 1000*(S-C.base.a0-C.base.j0-C.f0)≤S := of_decide_eq_true proof
    have hc : (1000:ℝ)*((S:ℝ)-C.base.a0-C.base.j0-C.f0)≤S := by exact_mod_cast h
    have a := box.1.2.2.1.1
    have j := box.1.2.2.2.1
    have f := box.2.1
    change (C.base.a0:ℝ)≤(S:ℝ)*v 2 at a
    change (C.base.j0:ℝ)≤(S:ℝ)*v 3 at j
    change (C.f0:ℝ)≤(S:ℝ)*v 4 at f
    have ma : (S:ℝ)*(v 2+v 3+v 4+v 5)=(S:ℝ) := by rw [mass,mul_one]
    apply six_thin_last five v vp ord mass
    norm_num [DirectCover.S] at *
    linarith only [hc,a,j,f,ma]
  | branch ax l r lh rh =>
    obtain ⟨okl,okr⟩ := Bool.and_eq_true_iff.mp proof
    have sub := five_clip_physical (d:=1) (r:=1) le_rfl v vp ord m B inx
    have domain := five_clip_domain 1 B dom
    cases ax with
    | some a =>
      obtain lft|rgt := child_contains (fiveClip 1 B).base a (spectralPoint (m:=2) v) sub.1
      · exact lh _ okl (child_domain domain a true sub.1) ⟨lft,sub.2⟩
      · exact rh _ okr (child_domain domain a false sub.1) ⟨rgt,sub.2⟩
    | none =>
      let C := fiveClip 1 B
      by_cases low : (S:ℝ)*spectralTail (m:=2) v 2≤((C.f0+C.f1)/2:ℤ)
      · exact lh _ okl domain ⟨sub.1,sub.2.1,low⟩
      · exact rh _ okr domain ⟨sub.1,le_of_not_ge low,sub.2.2⟩

#print axioms checkSix_sound
end
end VolumePaper.PairEnd.SixExplicitCore
