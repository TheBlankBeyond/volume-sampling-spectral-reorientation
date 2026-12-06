import VolumePaper.PairEndIntegralTemplate
import VolumePaper.PairEndFiniteWaterfilledHeads
import VolumePaper.PairEndFiniteFiveMoments
import VolumePaper.PairEndFiveAnalyticTargets

namespace VolumePaper.PairEnd.SixExplicitCore
open Finset Matrix VolumePaper.Model
open scoped BigOperators
noncomputable section

/-- Integer lift of the three direction core. Normalizing its actual
columns separates the common group signal and the independent flip. -/
def sixMatrix (T : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 6) (Fin 6) ℤ :=
  (Matrix.fromBlocks T (1 : Matrix (Fin 3) (Fin 3) ℤ) T (-1)).submatrix
    (@finSumFinEquiv 3 3).symm (@finSumFinEquiv 3 3).symm

theorem six_column_gram (T : Matrix (Fin 3) (Fin 3) ℤ)
    (pos : ∀ j,0<columnSquareNorm T j)
    (orth : ∀ j k : Fin 3,j≠k → ∑i,T i j*T i k=0) :
    (∀j,0<columnSquareNorm (sixMatrix T) j) ∧
    (∀ j k : Fin 6,j≠k → ∑i,sixMatrix T i j*sixMatrix T i k=0) := by
  let F := @finSumFinEquiv 3 3
  let M : Matrix (Fin 3⊕Fin 3) (Fin 3⊕Fin 3) ℤ := Matrix.fromBlocks T 1 T (-1)
  have gram (j k) : (∑i : Fin 6,sixMatrix T i (F j)*sixMatrix T i (F k))=
      (∑i : Fin 3⊕Fin 3,M i j*M i k) := by
    rw [← F.sum_comp]
    simp [sixMatrix,F,M]
  constructor
  · intro j
    obtain ⟨k,rfl⟩ := F.surjective j
    unfold columnSquareNorm
    rw [gram,Fintype.sum_sum_type]
    cases k with
    | inl a =>
      simp only [M,fromBlocks_apply₁₁,fromBlocks_apply₂₁]
      have h := pos a
      unfold columnSquareNorm at h
      linarith
    | inr a =>
      simp [M,fromBlocks_apply₁₂,fromBlocks_apply₂₂,Matrix.one_apply,ite_mul,mul_ite]
  · intro j k ne
    obtain ⟨u,rfl⟩ := F.surjective j
    obtain ⟨w,rfl⟩ := F.surjective k
    have different : u≠w := fun h=>ne (congrArg F h)
    rw [gram,Fintype.sum_sum_type]
    rcases u with u|u <;> rcases w with w|w
    · have e : u≠w := fun h=>different (congrArg Sum.inl h)
      simpa [M] using congrArg (fun z : ℤ=>z+z) (orth u w e)
    · simp [M,Matrix.one_apply,mul_ite]
    · simp [M,Matrix.one_apply,ite_mul]
    · have e : u≠w := fun h=>different (congrArg Sum.inr h)
      simp [M,Matrix.one_apply,ite_mul,mul_ite,e,Ne.symm e]

def lower (B : FiveSpectral.Box) : Fin 6→ℚ :=
  ![FiveSpectral.q B.b.lo/FiveSpectral.q B.h.hi,FiveSpectral.q B.b.lo,
    FiveSpectral.q B.a.lo,FiveSpectral.q B.j.lo,FiveSpectral.q B.f.lo,
    max 0 (1-FiveSpectral.q B.a.hi-FiveSpectral.q B.j.hi-FiveSpectral.q B.f.hi)]

def fits (B : FiveSpectral.Box) (v : Fin 6→ℝ) : Prop :=
  FiveSpectral.holds B.b (v 1) ∧ FiveSpectral.holds B.h (v 1/v 0) ∧
  FiveSpectral.holds B.a (v 2) ∧ FiveSpectral.holds B.j (v 3) ∧ FiveSpectral.holds B.f (v 4)

theorem lower_actual (B : FiveSpectral.Box) (v : Fin 6→ℝ) (vp : ∀i,0<v i)
    (fit : fits B v) (mass : v 2+v 3+v 4+v 5=1)
    (H : 0<FiveSpectral.q B.h.hi) :
    ∀i,((lower B i):ℝ)≤v i := by
  have h : 0<(FiveSpectral.q B.h.hi:ℝ) := by exact_mod_cast H
  obtain ⟨hb,hh,ha,hj,hf⟩ := fit
  have b := FiveSpectral.rationalEndpoints _ _ hb
  have H := FiveSpectral.rationalEndpoints _ _ hh
  have A := FiveSpectral.rationalEndpoints _ _ ha
  have J := FiveSpectral.rationalEndpoints _ _ hj
  have F := FiveSpectral.rationalEndpoints _ _ hf
  intro i
  fin_cases i
  · change ((FiveSpectral.q B.b.lo/FiveSpectral.q B.h.hi:ℚ):ℝ)≤v 0
    rw [Rat.cast_div,div_le_iff₀ h]
    exact b.1.trans (by simpa only [mul_comm] using (div_le_iff₀ (vp 0)).mp H.2)
  · exact b.1
  · exact A.1
  · exact J.1
  · exact F.1
  · change ((max 0 (1-FiveSpectral.q B.a.hi-FiveSpectral.q B.j.hi-FiveSpectral.q B.f.hi):ℚ):ℝ)≤v 5
    simp only [Rat.cast_max,Rat.cast_zero,Rat.cast_one,Rat.cast_sub]
    exact max_le (vp 5).le (by linarith only [mass,A.2,J.2,F.2])

#print axioms six_column_gram
#print axioms lower_actual

def sixMeanRat (B : FiveSpectral.Box) : ℚ :=
  let (U,V) := DirectCover.FiniteCompact.waterRat 1 B.a.lo B.j.lo B.f.lo
  let b := FiveSpectral.q B.b.hi
  let h := FiveSpectral.q B.h.lo
  3*((b*(b+U)+h*(b*U+V))/(b*(b+1)+h*(b+U)))

theorem six_mean_le (B : FiveSpectral.Box) (v : Fin 6→ℝ) (vp : ∀i,0<v i)
    (ord : Antitone v) (m : v 2+v 3+v 4+v 5=1) (fit : fits B v)
    (h0 : 0≤FiveSpectral.q B.h.lo) : y v 2≤(sixMeanRat B:ℝ) := by
  obtain ⟨b,h,a,j,f⟩ := fit
  have mass : (∑i : Fin 4,v (i.natAdd 2))=1 := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty]
    change v 2+(v 3+(v 4+(v 5+0)))=1
    linarith
  have H : 0≤(FiveSpectral.q B.h.lo:ℝ) := by exact_mod_cast h0
  have w := (physical_waterfilled_heads (r:=1) (N:=1) v vp ord mass le_rfl le_rfl
    _ _ _ (FiveSpectral.rationalEndpoints _ _ a).1 (FiveSpectral.rationalEndpoints _ _ j).1
    (FiveSpectral.rationalEndpoints _ _ f).1 _ _
    (FiveSpectral.rationalEndpoints _ _ b).2 H (FiveSpectral.rationalEndpoints _ _ h).1).2
  convert w using 1
  unfold sixMeanRat DirectCover.FiniteCompact.waterRat DirectCover.FiniteCompact.ratUnit
  unfold finiteQuot waterfilledTail WaterfilledTail.U WaterfilledTail.V WaterfilledTail.secondSum
    WaterfilledTail.thirdSum FiveSpectral.q
  push_cast
  norm_num [FiveSpectral.S,DirectCover.S]

def sixCheck (B : FiveSpectral.Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (delta : ℚ) : Bool :=
  let L := lower B
  let Q := sixMatrix T
  decide (0≤FiveSpectral.q B.h.lo ∧ 0<FiveSpectral.q B.h.hi ∧ 5/6<delta ∧
    (∀ j,0<columnSquareNorm T j) ∧ (∀ j k : Fin 3,j≠k → ∑ i,T i j*T i k=0) ∧
    (∀ i,0≤L i) ∧ (∀ i j : Fin 6,i≠j → 0 < integralTemplateDen Q L i j ∧
      delta*sixMeanRat B*integralTemplateDen Q L i j ≤ integralTemplateNum Q L i j))

theorem sixCheck_sound (B : FiveSpectral.Box) (T : Matrix (Fin 3) (Fin 3) ℤ) (delta : ℚ)
    (checked : sixCheck B T delta=true) (v : Fin 6→ℝ) (vp : ∀i,0<v i)
    (ord : Antitone v) (m : v 2+v 3+v 4+v 5=1) (fit : fits B v) :
    (5:ℝ)/6<rho v 2 := by
  obtain ⟨h0,h1,δ,cn,cr,L0,p⟩ := of_decide_eq_true checked
  obtain ⟨N,R⟩ := six_column_gram T cn cr
  have ld := integral_template_physical (by decide : 2≤6) (sixMatrix T) N R
    (lower B) L0 v vp (lower_actual B v vp fit m h1) (delta*sixMeanRat B) p
  have u := six_mean_le B v vp ord m fit h0
  have d' : ((5/6:ℚ):ℝ)<delta := by exact_mod_cast δ
  have d : (5:ℝ)/6<delta := by simpa only [Rat.cast_div,Rat.cast_ofNat] using d'
  have d0 : 0≤(delta:ℝ) := (by norm_num : (0:ℝ)≤5/6).trans d.le
  have y0 := universal_y_positive (by decide : 2<6) v vp
  apply (lt_div_iff₀ y0).mpr
  exact ((mul_lt_mul_of_pos_right d y0).trans_le
    (mul_le_mul_of_nonneg_left u d0)).trans_le (by exact_mod_cast ld)

#print axioms sixCheck_sound
end
end VolumePaper.PairEnd.SixExplicitCore
