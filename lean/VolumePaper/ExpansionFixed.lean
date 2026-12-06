import VolumePaper.Deletion
import VolumePaper.UniversalHarmonic
import Mathlib.Tactic.FieldSimp

namespace VolumePaper.ExpansionFixed
open VolumeGeneral

private theorem coefficients_nonneg (w : List ℝ) (hw : ∀ a ∈ w, 0 ≤ a) (j : ℤ) :
    0 ≤ esp w j := by
  induction w generalizing j with
  | nil => simp only [esp]; split <;> norm_num
  | cons a w ih =>
    have ha := hw a List.mem_cons_self
    have ht : ∀ b ∈ w, 0 ≤ b := fun b hb => hw b (List.mem_cons_of_mem a hb)
    exact add_nonneg (ih ht j) (mul_nonneg ha (ih ht (j-1)))

/-- Adding a single nonnegative weight increases the adjacent elementary
quotient by at most that weight, uniformly in the remaining spectrum. -/
theorem weight_increment (w : List ℝ) (hw : ∀ a ∈ w, 0 ≤ a) (j : ℤ)
    (h : 0 < esp w j) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ esp (x :: w) (j+1)/esp (x :: w) j - esp w (j+1)/esp w j ∧
    esp (x :: w) (j+1)/esp (x :: w) j - esp w (j+1)/esp w j ≤ x := by
  let A := esp w (j-1)
  let B := esp w j
  let C := esp w (j+1)
  have hA : 0 ≤ A := coefficients_nonneg w hw _
  have hB : 0 < B := h
  have hC : 0 ≤ C := coefficients_nonneg w hw _
  have hDen : 0 < B+x*A := add_pos_of_pos_of_nonneg hB (mul_nonneg hx hA)
  have hNewton : A*C ≤ B*B := esp_cross w hw j j le_rfl
  simp only [esp, add_sub_cancel_right]
  change 0 ≤ (C+x*B)/(B+x*A)-C/B ∧ (C+x*B)/(B+x*A)-C/B ≤ x
  constructor
  · rw [sub_nonneg, div_le_div_iff₀ hB hDen]
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hNewton)]
  · rw [sub_le_iff_le_add, ← sub_nonneg]
    field_simp [hB.ne',hDen.ne']
    all_goals first
      | positivity
      | nlinarith only [mul_nonneg (mul_nonneg hx hA) hC,
          mul_nonneg (mul_nonneg (sq_nonneg x) hA) hB.le]

/-- Replacing one eigenweight by two nonnegative pieces of equal total mass
increases the adjacent elementary quotient. The polynomial comparison also
covers both boundary denominators. -/
theorem split_weight (w : List ℝ) (hw : ∀ a ∈ w, 0 ≤ a) (j : ℤ)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    esp ((x+y) :: w) (j+1) * esp (x :: y :: w) j ≤
      esp (x :: y :: w) (j+1) * esp ((x+y) :: w) j := by
  let A := esp w (j-1-1)
  let B := esp w (j-1)
  let C := esp w j
  let D := esp w (j+1)
  have H1 : A*D ≤ B*C := esp_cross w hw (j-1) j (by omega)
  have H2 : A*C ≤ B*B := by
    simpa [A,B,C] using esp_cross w hw (j-1) (j-1) le_rfl
  simp only [esp, add_sub_cancel_right]
  change (D+(x+y)*C)*(C+y*B+x*(B+y*A)) ≤ (D+y*C+x*(C+y*B))*(C+(x+y)*B)
  nlinarith only [mul_nonneg (mul_nonneg hx hy) (sub_nonneg.mpr H1),
    mul_nonneg (mul_nonneg (mul_nonneg hx hy) (add_nonneg hx hy)) (sub_nonneg.mpr H2)]

#print axioms weight_increment
#print axioms split_weight

/-- Supporting-plane inequality for the physical trace inverse, without
a differentiability assumption on any path between the two Gram blocks. -/
theorem trace_inverse_tangent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (ha : A.PosDef) (hb : B.PosDef) :
    2 * A⁻¹.trace - (A⁻¹ * B * A⁻¹).trace ≤ B⁻¹.trace := by
  let H := A⁻¹ - B⁻¹
  have hstar : H.conjTranspose = H := by
    rw [show H=A⁻¹-B⁻¹ from rfl,Matrix.conjTranspose_sub,ha.inv.isHermitian.eq,hb.inv.isHermitian.eq]
  have h := (hb.posSemidef.mul_mul_conjTranspose_same H).trace_nonneg
  rw [hstar] at h
  have hu := (Matrix.isUnit_iff_isUnit_det B).mp hb.isUnit
  have hid : H * B * H = A⁻¹ * B * A⁻¹ - A⁻¹ - A⁻¹ + B⁻¹ := by
    dsimp [H]
    rw [Matrix.sub_mul,Matrix.nonsing_inv_mul _ hu,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.one_mul,Matrix.mul_assoc A⁻¹ B B⁻¹,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one]
    abel
  rw [hid,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_sub] at h
  linarith

/-- In a unit-ridge signal block, equal physical signal rows force a
nonpositive off-diagonal of the inverse square. Scaling gives every ridge. -/
theorem repeated_inverse_square_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (hg : G.PosSemidef) (i j : ι) (hij : i ≠ j)
    (heq : ∀ k, G i k = G j k) :
    (((1 + G)⁻¹ : Matrix ι ι ℝ) ^ 2) i j ≤ 0 := by
  let A : Matrix ι ι ℝ := 1+G
  let H := A⁻¹
  let T := G+G+G*G
  have hA : A.PosDef := Matrix.PosDef.one.add_posSemidef hg
  have hu := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAH : A*H=1 := Matrix.mul_nonsing_inv _ hu
  have hHA : H*A=1 := Matrix.nonsing_inv_mul _ hu
  have hT : T=A*A-1 := by
    dsimp [T,A]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one]
    abel
  have hpsd : T.PosSemidef := (hg.add hg).add (by simpa [pow_two] using hg.pow 2)
  have hleft : H*T*H=1-H*H := by
    rw [hT,Matrix.mul_sub,← Matrix.mul_assoc,hHA,Matrix.one_mul,Matrix.mul_one,
      Matrix.sub_mul,hAH]
  have hright : T*(H*H)=1-H*H := by
    rw [hT,Matrix.sub_mul,Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc A A H,
      hAH,Matrix.mul_one,hAH]
  have M := hpsd.mul_mul_conjTranspose_same H
  rw [show H.conjTranspose=H from hA.inv.isHermitian.eq,hleft] at M
  have hdiag := M.diag_nonneg (i:=j)
  have rowT (k : ι) : T i k = T j k := by
    simp only [T,Matrix.add_apply,Matrix.mul_apply,heq]
  have row (k : ι) : (T*(H*H)) i k = (T*(H*H)) j k := by
    simp only [Matrix.mul_apply,rowT]
  have hsame := row j
  rw [hright,Matrix.sub_apply,Matrix.one_apply_ne hij,zero_sub] at hsame
  change (H^2) i j ≤ 0
  rw [pow_two]
  linarith

#print axioms trace_inverse_tangent
#print axioms repeated_inverse_square_sign
end VolumePaper.ExpansionFixed

