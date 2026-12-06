import VolumePaper.MultiEndInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators

noncomputable def groupAngle (q i : ℕ) : ℝ := (2*(i:ℝ)+1)*π/(2*q)

private theorem cosine_telescope (q : ℕ) (x : ℝ) :
    2*sin x*(∑i∈range q,cos ((2*(i:ℝ)+1)*x))=sin (2*q*x) := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,Nat.cast_succ]
    let a := (2*(n:ℝ)+1)*x
    have eq₁ : 2*(n+1:ℝ)*x=a+x := by dsimp [a]; ring
    have eq₂ : 2*(n:ℝ)*x=a-x := by dsimp [a]; ring
    rw [eq₁,eq₂,sin_add,sin_sub]
    dsimp only [a]
    ring

theorem group_cosine_sum {q j : ℕ} (jp : 0<j) (size : j<2*q) :
    (∑i : Fin q,cos (groupAngle q i * j)) = 0 := by
  let x := π*(j:ℝ)/(2*q)
  have qp : 0<(q:ℝ) := by exact_mod_cast (show 0<q by omega)
  have xp : 0<x := div_pos (mul_pos pi_pos (by exact_mod_cast jp)) (by positivity)
  have hi : x<π := by
    apply (div_lt_iff₀ (by positivity : 0<2*(q:ℝ))).mpr
    have sz : (j:ℝ)<2*q := by exact_mod_cast size
    linarith only [mul_lt_mul_of_pos_left sz pi_pos]
  have pos := sin_pos_of_pos_of_lt_pi xp hi
  have eq := cosine_telescope q x
  have endpt : 2*(q:ℝ)*x=(j:ℝ)*π := by dsimp [x]; field_simp
  rw [endpt,sin_nat_mul_pi] at eq
  have z := (mul_eq_zero.mp eq).resolve_left (mul_pos (by norm_num) pos).ne'
  rw [Fin.sum_univ_eq_sum_range (fun i=>cos (groupAngle q i*j)) q]
  convert z using 1
  apply sum_congr rfl; intro i _
  congr 1
  dsimp [groupAngle,x]
  ring

private theorem cosine_orthogonality_ordered {q : ℕ} [NeZero q] (j k : Fin q) (lejk : j≤k) :
    2*(∑i : Fin q,cos (groupAngle q i*j)*cos (groupAngle q i*k)) =
      (if j=k then (q:ℝ) else 0)+(if j=0 ∧ k=0 then (q:ℝ) else 0) := by
  have kn : j.val≤k.val := lejk
  have pair (i : Fin q) :
      2*(cos (groupAngle q i*j)*cos (groupAngle q i*k)) =
        cos (groupAngle q i*(k.val-j.val:ℕ))+cos (groupAngle q i*(j.val+k.val:ℕ)) := by
    rw [Nat.cast_sub kn,Nat.cast_add,mul_sub,mul_add,cos_sub,cos_add]
    ring
  rw [mul_sum]
  simp_rw [pair]
  rw [sum_add_distrib]
  congr 1
  · by_cases h : j=k
    · subst k; simp
    · rw [if_neg h]
      exact group_cosine_sum (q:=q) (j:=k.val-j.val) (Nat.sub_pos_of_lt (lt_of_le_of_ne kn (fun hk=>h (Fin.ext hk))))
        (by have := k.isLt; omega)
  · by_cases h : j=0 ∧ k=0
    · rw [h.1,h.2]; simp
    · rw [if_neg h]
      exact group_cosine_sum (q:=q) (j:=j.val+k.val)
        (by by_contra! zero; apply h; constructor <;> apply Fin.ext <;> change _=0 <;> omega)
        (by have := k.isLt; have := j.isLt; omega)

/-- Real discrete cosine axes give a flat signal vector and a uniform
entry bound on every contrast mode at every positive group population. -/
theorem real_flat_group_contrasts (q : ℕ) (positive : 0<q) :
    ∃O : Square q,Orthogonal O ∧ (∀i,O i ⟨0,positive⟩=(sqrt (q:ℝ))⁻¹) ∧
      ∀i j,(O i j)^2≤2/(q:ℝ) := by
  letI : NeZero q := ⟨positive.ne'⟩
  have qp : 0<(q:ℝ) := by exact_mod_cast positive
  let c (j : Fin q) := if j=0 then (sqrt (q:ℝ))⁻¹ else sqrt (2/(q:ℝ))
  let O : Square q := fun i j=>c j*cos (groupAngle q i*j)
  have diag (j k : Fin q) :
      2*(∑i : Fin q,cos (groupAngle q i*j)*cos (groupAngle q i*k)) =
      (if j=k then (q:ℝ) else 0)+(if j=0 ∧ k=0 then (q:ℝ) else 0) := by
    rcases le_total j k with h|h
    · exact cosine_orthogonality_ordered j k h
    · have e := cosine_orthogonality_ordered k j h
      simpa only [mul_comm (cos (groupAngle q _*k)),show (k=j)=(j=k) from propext eq_comm,
        show (k=0 ∧ j=0)=(j=0 ∧ k=0) from propext and_comm] using e
  refine ⟨O,?_,?_,?_⟩
  · ext j k
    change (∑i : Fin q,(c j*cos (groupAngle q i*j))*(c k*cos (groupAngle q i*k)))=(1 : Square q) j k
    rw [show (∑i : Fin q,(c j*cos (groupAngle q i*j))*(c k*cos (groupAngle q i*k))) =
      (c j*c k)*(∑i : Fin q,cos (groupAngle q i*j)*cos (groupAngle q i*k)) by
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring]
    have h := diag j k
    by_cases jk : j=k
    · subst k
      by_cases jz : j=0
      · simp only [if_pos rfl,jz,true_and,if_true] at h
        simp only [c,if_pos jz,Matrix.one_apply_eq]
        rw [←sq,inv_pow,sq_sqrt qp.le]
        apply (inv_mul_eq_iff_eq_mul₀ qp.ne').mpr
        rw [jz]
        linarith only [h]
      · simp only [if_pos rfl,jz,false_and,if_false,add_zero] at h
        simp only [c,if_neg jz,Matrix.one_apply_eq]
        rw [←sq,sq_sqrt (by positivity)]
        field_simp
        simp only [if_true,←sq] at h
        linarith only [h]
    · have nz : ¬(j=0 ∧ k=0) := fun h=>jk (h.1.trans h.2.symm)
      rw [if_neg jk,if_neg nz,zero_add] at h
      have z := (mul_eq_zero.mp h).resolve_left (by norm_num)
      simp [z,Matrix.one_apply,jk]
  · intro i; simp [O,c,show (⟨0,positive⟩:Fin q)=0 from rfl]
  · intro i j
    have norm : (cos (groupAngle q i*j))^2≤1 := by
      nlinarith only [sin_sq_add_cos_sq (groupAngle q i*j),sq_nonneg (sin (groupAngle q i*j))]
    have cb : (c j)^2≤2/(q:ℝ) := by
      by_cases h : j=0
      · simp only [c,if_pos h,inv_pow,sq_sqrt qp.le]
        rw [←one_div]; exact div_le_div_of_nonneg_right (by norm_num) qp.le
      · simp only [c,if_neg h,sq_sqrt (by positivity : 0≤2/(q:ℝ)),le_refl]
    change (c j*cos (groupAngle q i*j))^2≤2/(q:ℝ)
    rw [mul_pow]
    calc (c j)^2*cos (groupAngle q i*j)^2 ≤ (c j)^2*1 := mul_le_mul_of_nonneg_left norm (sq_nonneg _)
         _ ≤ _ := by simpa only [mul_one] using cb

#print axioms real_flat_group_contrasts
end VolumePaper.MultiEnd
