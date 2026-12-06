import VolumePaper.PairEndSixExplicitCore
import VolumePaper.PairEndCommonMinorFactor

namespace VolumePaper.PairEnd.SixExplicitCore
open Finset Matrix VolumePaper.Model
open scoped BigOperators

def pairCorner {R : Type*} [One R] (l : Fin 6→R) (i j : Fin 6) : Fin 6→R :=
  if i.val%3=j.val%3 then Function.update l ⟨3+i.val%3,by omega⟩ 1 else l

theorem grouped_rows_equal (T : Matrix (Fin 3) (Fin 3) ℤ) (i j a : Fin 6)
    (same : i.val%3=j.val%3) (avoid : a≠⟨3+i.val%3,by omega⟩) :
    sixMatrix T i a=sixMatrix T j a := by
  let F := @finSumFinEquiv 3 3
  obtain ⟨r,rfl⟩ := F.surjective i
  obtain ⟨s,rfl⟩ := F.surjective j
  obtain ⟨c,rfl⟩ := F.surjective a
  have left (u : Fin 3) : (F (.inl u)).val%3=u.val := by
    change u.val%3=u.val
    exact Nat.mod_eq_of_lt u.isLt
  have right (u : Fin 3) : (F (.inr u)).val%3=u.val := by
    change (3+u.val)%3=u.val
    omega
  rcases r with r|r <;> rcases s with s|s
  · exact congrArg (fun z=>sixMatrix T (F (.inl z)) (F c))
      (Fin.ext (by simpa only [left] using same))
  · have E : r=s := Fin.ext (by simpa only [left,right] using same)
    subst s
    rcases c with c|c
    · simp [sixMatrix,F]
    · have N : r≠c := by
        intro e
        subst c
        apply avoid
        apply Fin.ext
        simp only [left]
        rfl
      simp [sixMatrix,F,Matrix.one_apply,N]
  · have E : r=s := Fin.ext (by simpa only [left,right] using same)
    subst s
    rcases c with c|c
    · simp [sixMatrix,F]
    · have N : r≠c := by
        intro e
        subst c
        apply avoid
        apply Fin.ext
        simp only [right]
        rfl
      simp [sixMatrix,F,Matrix.one_apply,N]
  · exact congrArg (fun z=>sixMatrix T (F (.inr z)) (F c))
      (Fin.ext (by simpa only [right] using same))

theorem canceled_six_quotient_physical (T : Matrix (Fin 3) (Fin 3) ℤ)
    (cn : ∀ j,0<columnSquareNorm T j)
    (co : ∀ j k : Fin 3,j≠k → ∑i,T i j*T i k=0)
    (l : Fin 6→ℚ) (l0 : ∀ j,0≤l j) (v : Fin 6→ℝ) (vp : ∀ j,0<v j)
    (lv : ∀ j,(l j:ℝ)≤v j) (q : ℚ)
    (cert : ∀ i j : Fin 6,i≠j →
      let c := pairCorner l i j
      0 < integralTemplateDen (sixMatrix T) c i j ∧
      q*integralTemplateDen (sixMatrix T) c i j ≤ integralTemplateNum (sixMatrix T) c i j) :
    (q:ℝ)≤x v 2 := by
  obtain ⟨N,R⟩ := six_column_gram T cn co
  let Z := sixMatrix T
  let O := normalizedIntegralCore Z
  have ho := normalized_integral_core Z N R
  apply x_lower_of_orientation (by decide) v vp O ho
  intro I ic
  obtain ⟨i,j,dij,rfl⟩ := card_eq_two.mp ic
  let c := pairCorner l i j
  let w (a : Fin 6) : ℝ := c a
  have den : (∑a,∑b,w a*w b*pairWeight (O i) (O j) a b)=
      (integralTemplateDen Z c i j:ℝ) := by
    unfold integralTemplateDen
    push_cast
    simp only [O,integral_weight_physical Z N,w]
  have num : (∑a,∑b,w a*w b*pairWeight (O i) (O j) a b*((∑z,w z)-w a-w b))=
      (integralTemplateNum Z c i j:ℝ) := by
    unfold integralTemplateNum
    push_cast
    simp only [O,integral_weight_physical Z N,w]
  have positiveDen : 0<(∑a,∑b,w a*w b*pairWeight (O i) (O j) a b) := by
    rw [den]
    exact_mod_cast (cert i j dij).1
  have quotient : (q:ℝ)≤pairQuotient O i j w := by
    unfold pairQuotient
    dsimp only
    rw [num,den]
    exact (le_div_iff₀ (den ▸ positiveDen)).mpr (by exact_mod_cast (cert i j dij).2)
  let u (a : Fin 6) : ℝ := l a
  by_cases same : i.val%3=j.val%3
  · let p : Fin 6 := ⟨3+i.val%3,by omega⟩
    have uw : Function.update u p 1=w := by
      funext a
      unfold w c pairCorner
      rw [if_pos same]
      by_cases ap : a=p
      · subst a
        simp [p]
      · change Function.update u p 1 a=((Function.update l p 1 a:ℚ):ℝ)
        simp [Function.update_of_ne ap,u]
    have absent (a b : Fin 6) (aa : a≠p) (bb : b≠p) :
        pairWeight (O i) (O j) a b=0 := by
      have A := grouped_rows_equal T i j a same aa
      have B := grouped_rows_equal T i j b same bb
      have OA : O i a=O j a := by simp only [O,Z,normalizedIntegralCore,A]
      have OB : O i b=O j b := by simp only [O,Z,normalizedIntegralCore,B]
      unfold pairWeight
      rw [OA,OB]
      ring
    obtain ⟨pD,pQ⟩ := common_minor_column_cancel O i j p u (vp p) absent (uw.symm ▸ positiveDen)
    have ge (a) : 0≤Function.update u p (v p) a := by
      by_cases ap : a=p
      · subst a
        simpa only [Function.update_self] using (vp p).le
      · simpa [Function.update_of_ne ap,u] using Rat.cast_nonneg.mpr (l0 a)
    have le (a) : Function.update u p (v p) a≤v a := by
      by_cases ap : a=p
      · subst a
        rw [Function.update_self]
      · simpa [Function.update_of_ne ap,u] using lv a
    rw [uw] at pQ
    rw [←pQ] at quotient
    exact quotient.trans (pair_residual_lower_corner O ho dij _ v ge vp le pD)
  · have wc : w=u := by funext a; simp [w,c,pairCorner,same,u]
    rw [wc] at quotient positiveDen
    exact quotient.trans (pair_residual_lower_corner O ho dij _ v (fun a=>Rat.cast_nonneg.mpr (l0 a))
      vp lv positiveDen)

#print axioms grouped_rows_equal
#print axioms canceled_six_quotient_physical
end VolumePaper.PairEnd.SixExplicitCore
