import VolumePaper.PairEndSmallCountAssembly
import VolumePaper.PairEndFiveExactAssembly
import VolumePaper.PairEndOnsetPhysical

namespace VolumePaper.PairEnd
open Finset VolumePaper.Model DirectCover
open scoped BigOperators
noncomputable section

/-- The six-coordinate forest supplies this normalized four-tail result,
including the thin-last branch. -/
def SixCertifiedSmall : Prop :=
  ∀v : Fin 6→ℝ,(∀i,0<v i) → Antitone v → v 2+v 3+v 4+v 5=1 →
    v 1≤42 → (5:ℝ)/6<rho v 2

/-- Physical compact result on a padded tail, in the units of the original
positive spectrum. N is the certified rounded count and R is the head cap. -/
def PaddedSmallCompact (N : ℕ) (R : ℝ) : Prop :=
  ∀{r : ℕ},r+3≤N → roundedTailCount (r+3)≤N →
    ∀v : Fin (2+(r+3))→ℝ,(∀i,0<v i) → Antitone v →
    (∑i : Fin (r+3),v (i.natAdd 2))=1 →
    (1/10≤v ((1:Fin 2).castAdd (r+3)) ∧ v ((1:Fin 2).castAdd (r+3))≤R) →
    7/9+2/(9*(N:ℝ))<rho v 2

/-- The checked 22-tail onset certificate also covers 20 and 21 actual
tail coordinates by padding. -/
theorem certified_small_padded22 : PaddedSmallCompact 22 54 := by
  intro r size _ v vp ord mass bb
  exact Onset.compact_finite_tail_onset_padded (m:=r+1) (N:=22) (by decide) size v vp ord mass bb

theorem certified_small_count_assembly
    (five : ∀v : Fin 5→ℝ,(∀i,0<v i) → fiveDirectConstant<rho v 2)
    (six : SixCertifiedSmall) (seven : PaddedSmallCompact 7 42)
    (ten : PaddedSmallCompact 10 21) (thirteen : PaddedSmallCompact 13 21)
    (sixteen : PaddedSmallCompact 16 21) (nineteen : PaddedSmallCompact 19 21) :
    SmallCountCompactLower := by
  intro m hi v vp ord mass head
  by_cases m0:m=0
  · subst m
    have sh : (4:ℝ)<Real.sqrt 17 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have st : (5:ℝ)/6<fiveDirectConstant := by dsimp [fiveDirectConstant];linarith only [sh]
    have ht : 7/9+2/(9*(roundedTailCount (0+3):ℝ))=(5:ℝ)/6 := by norm_num [roundedTailCount]
    rw [ht];exact st.trans (five v vp)
  by_cases m1:m=1
  · subst m
    have total : v 2+v 3+v 4+v 5=1 := by
      change (∑j : Fin 4,v (j.natAdd 2))=1 at mass
      rw [Fin.sum_univ_four] at mass
      exact mass
    have ht : 7/9+2/(9*(roundedTailCount (1+3):ℝ))=(5:ℝ)/6 := by norm_num [roundedTailCount]
    rw [ht];exact six v vp ord total (by simpa [smallCountHeadCutoff] using head)
  let M := roundedTailCount (m+3)
  have mm : m+3≤M := (rounded_tail_count_bounds (by omega : 1≤m+3)).1
  have shape : M=7 ∨ M=10 ∨ M=13 ∨ M=16 ∨ M=19 ∨ M=22 := by
    unfold M roundedTailCount
    omega
  have seven_le : 7≤M := by omega
  by_cases small : v ((1:Fin 2).castAdd (m+3))≤1/10
  · have bound := pair_small_head_in_order (r:=m+2) v vp ord (by rw [mass];linarith only [small])
    have mr : (7:ℝ)≤M := by exact_mod_cast seven_le
    have cmp : 2/(9*(M:ℝ))≤2/(9*7:ℝ) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num);linarith only [mr]
    exact lt_of_lt_of_le (show 7/9+2/(9*(M:ℝ))<9/11 by linarith only [cmp]) bound
  have hb := (lt_of_not_ge small).le
  have upper : v ((1:Fin 2).castAdd (m+3))≤42 := by
    unfold smallCountHeadCutoff at head
    split at head <;> linarith only [head]
  have useBlock (N : ℕ) (R : ℝ) (cert : PaddedSmallCompact N R) (eq:M=N)
      (ub:v ((1:Fin 2).castAdd (m+3))≤R) : 7/9+2/(9*(M:ℝ))<rho v 2 := by
    rw [eq]
    exact cert (mm.trans_eq eq) eq.le v vp ord mass ⟨hb,ub⟩
  rcases shape with h|h
  · exact useBlock 7 42 seven h upper
  have mh : m+3≠7 := by
    intro h7;have e : M=7 := by simp [M,h7,roundedTailCount]
    omega
  have ub : v ((1:Fin 2).castAdd (m+3))≤21 := by
    simpa [smallCountHeadCutoff,show m+3≠3 by omega,show m+3≠4 by omega,mh,m0,m1] using head
  rcases h with h|h|h|h|h
  · exact useBlock 10 21 ten h ub
  · exact useBlock 13 21 thirteen h ub
  · exact useBlock 16 21 sixteen h ub
  · exact useBlock 19 21 nineteen h ub
  · exact useBlock 22 54 certified_small_padded22 h (ub.trans (by norm_num))

#print axioms certified_small_padded22
#print axioms certified_small_count_assembly
end
end VolumePaper.PairEnd


