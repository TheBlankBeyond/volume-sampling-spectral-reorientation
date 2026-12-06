import VolumePaper.FrameModel
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

def reflectionScale {n : ℕ} (w : Fin n→ℤ) : ℤ := ∑ i,w i*w i

def integerReflection {n : ℕ} (w : Fin n→ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  reflectionScale w • 1-2 • vecMulVec w w

theorem reflection_scale_pos {n : ℕ} (w : Fin n→ℤ) (nz : ∃i,w i≠0) :
    0<reflectionScale w := by
  obtain ⟨i,hi⟩ := nz
  unfold reflectionScale
  exact (mul_self_pos.mpr hi).trans_le (single_le_sum (fun j _ => mul_self_nonneg (w j)) (mem_univ i))

theorem integer_reflection_transpose {n : ℕ} (w : Fin n→ℤ) :
    (integerReflection w)ᵀ=integerReflection w := by
  ext i j
  simp only [transpose_apply,integerReflection,sub_apply,smul_apply,smul_eq_mul,vecMulVec_apply]
  by_cases hij : i=j
  · subst j; rfl
  · simp [Matrix.one_apply,hij,Ne.symm hij,mul_comm]

theorem integer_reflection_squared {n : ℕ} (w : Fin n→ℤ) :
    integerReflection w*integerReflection w=(reflectionScale w)^2 • 1 := by
  let R := vecMulVec w w
  let s := reflectionScale w
  have RR : R*R=s • R := by
    ext i j
    simp only [R,s,reflectionScale,Matrix.mul_apply,vecMulVec_apply,smul_apply,smul_eq_mul,sum_mul]
    exact sum_congr rfl (fun a _ => by ring)
  change (s • (1:Matrix (Fin n) (Fin n) ℤ)-2 • R)*(s • 1-2 • R)=s^2 • 1
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.one_mul,smul_smul,RR]
  rw [pow_two]
  ext i j
  simp only [sub_apply,smul_apply,smul_eq_mul]
  ring

def integerReflectionProduct {n : ℕ} (deck : List (Fin n→ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  (deck.map integerReflection).prod

def reflectionProductScale {n : ℕ} (deck : List (Fin n→ℤ)) : ℤ :=
  (deck.map reflectionScale).prod

theorem integer_reflection_product_gram {n : ℕ} (deck : List (Fin n→ℤ)) :
    (integerReflectionProduct deck)ᵀ*(integerReflectionProduct deck)=(reflectionProductScale deck)^2 • 1 := by
  induction deck with
  | nil => simp [integerReflectionProduct,reflectionProductScale]
  | cons w deck ih =>
    change (integerReflection w*integerReflectionProduct deck)ᵀ*
      (integerReflection w*integerReflectionProduct deck)=(reflectionScale w*reflectionProductScale deck)^2 • 1
    rw [transpose_mul,integer_reflection_transpose,Matrix.mul_assoc,←Matrix.mul_assoc (integerReflection w),
      integer_reflection_squared,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,ih,smul_smul,mul_pow]

theorem reflection_product_scale_pos {n : ℕ} (deck : List (Fin n→ℤ))
    (valid : ∀w∈deck,∃i,w i≠0) : 0<reflectionProductScale deck := by
  induction deck with
  | nil => simp [reflectionProductScale]
  | cons w deck ih =>
    exact mul_pos (reflection_scale_pos w (valid _ (by simp))) (ih (fun a ma => valid a (by simp [ma])))

noncomputable def reflectedOrientation {n : ℕ} (deck : List (Fin n→ℤ)) : Square n :=
  fun i j => (integerReflectionProduct deck i j:ℝ)/(reflectionProductScale deck:ℝ)

/-- Every list of nonzero integer reflection normals admits exactly the
real orthogonal orientation that the rational interval checker assumes. -/
theorem reflected_orientation_orthogonal {n : ℕ} (deck : List (Fin n→ℤ))
    (valid : ∀w∈deck,∃i,w i≠0) :
    Orthogonal (reflectedOrientation deck) := by
  let H := integerReflectionProduct deck
  let s : ℝ := reflectionProductScale deck
  have sp : 0<s := by
    dsimp [s]
    exact_mod_cast reflection_product_scale_pos deck valid
  have gram : Hᵀ*H=(reflectionProductScale deck)^2 • 1 := integer_reflection_product_gram deck
  change (reflectedOrientation deck)ᵀ*reflectedOrientation deck=1
  ext i j
  have h := congrFun (congrFun gram i) j
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul] at h
  have eq : (∑a,((H a i:ℤ):ℝ)*((H a j:ℤ):ℝ))=s^2*(1:Square n) i j := by
    simp only [Matrix.one_apply] at h ⊢
    by_cases hij : i=j
    · simp [hij] at h ⊢
      dsimp [s]
      exact_mod_cast h
    · simp [hij] at h ⊢
      exact_mod_cast h
  change (∑a,((H a i:ℤ):ℝ)/s*(((H a j:ℤ):ℝ)/s))=(1:Square n) i j
  calc
    _ = (∑a,((H a i:ℤ):ℝ)*((H a j:ℤ):ℝ))*(s*s)⁻¹ := by
      rw [sum_mul]
      exact sum_congr rfl (fun a _ => by rw [div_mul_div_comm,div_eq_mul_inv])
    _ = _ := by rw [eq,pow_two]; field_simp [sp.ne']

#print axioms reflected_orientation_orthogonal
end VolumePaper.PairEnd
