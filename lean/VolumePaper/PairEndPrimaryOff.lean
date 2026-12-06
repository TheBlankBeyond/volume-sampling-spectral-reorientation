import VolumePaper.PairEndPrimaryCov
import VolumePaper.PairEndLiftLimit

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model Hartley
open scoped BigOperators

private theorem symmetric_entry {ι : Type*} [Fintype ι] {D : Matrix ι ι ℝ} (hD : D.PosSemidef)
    (i j : ι) : D j i=D i j := by
  have H := hD.isHermitian.apply i j
  simpa using H

theorem primary_off_diagonal_control (h : ℕ) (Q : Square 3) (a : Fin 3 → ℝ)
    (u : Fin 3 → ℕ → ℝ) (hn : ∀ g j,0≤u g j) (hu : ∀g,Antitone (u g))
    (i j : Fin (2*h+1)) (g : Fin 3) :
    |((2*h+1:ℕ):ℝ)*primaryCov (oddBasis h) Q a (fun g j => u g j) (i,g) (j,g)-
      orientation a Q g g| ≤ (∑j : Fin (2*h+1),bulkWeight (u g) j)+(u g 0-u g (2*h)) := by
  let N : ℝ := (2*h+1:ℕ)
  have hN : 0<N := by dsimp [N]; positivity
  let b (g : Fin 3) (j : Fin (2*h)) := u g j
  let D := N • primaryCov (oddBasis h) Q 0 b
  have hD : D.PosSemidef := by
    have hW : ∀x,0≤cellWeights (0 : Fin 3 → ℝ) b x := by
      rintro ⟨l,g⟩
      refine Fin.cases ?_ (fun z => ?_) l
      · simp [cellWeights]
      · exact hn g z
    exact ((posSemidef_diagonal_iff.mpr hW).mul_mul_conjTranspose_same
      (primaryBasis (oddBasis h) Q)).smul hN.le
  let M := (∑j : Fin (2*h+1),bulkWeight (u g) j)+(u g 0-u g (2*h))
  have zeroC : orientation (0 : Fin 3 → ℝ) Q=0 := by simp [orientation]
  have bound (k : Fin (2*h+1)) : D (k,g) (k,g)≤M := by
    have H := (abs_le.mp (primary_diagonal_control h Q (0 : Fin 3 → ℝ) u hu k g)).2
    rw [zeroC] at H
    change N*primaryCov _ _ _ _ _ _≤_
    dsimp only [M]
    simpa only [Matrix.zero_apply,zero_add,sub_le_iff_le_add',b,N] using H
  have hd (k : Fin (2*h+1)) : 0≤D (k,g) (k,g) := hD.diag_nonneg
  have hM := (hd i).trans (bound i)
  let e : Fin 2 → Cell (2*h) := ![(i,g),(j,g)]
  have hd₂ := (hD.submatrix e).det_nonneg
  rw [Matrix.det_fin_two] at hd₂
  change 0≤D (i,g) (i,g)*D (j,g) (j,g)-D (i,g) (j,g)*D (j,g) (i,g) at hd₂
  rw [symmetric_entry hD (i,g) (j,g)] at hd₂
  have hs := mul_le_mul (bound i) (bound j) (hd j) hM
  have hentry : |D (i,g) (j,g)|≤M := by
    rw [abs_le]
    constructor <;> nlinarith only [hs,hd₂,hM]
  have E : N*primaryCov (oddBasis h) Q a b (i,g) (j,g)-orientation a Q g g=D (i,g) (j,g) := by
    change N*primaryCov _ _ _ _ _ _-_=N*primaryCov _ _ _ _ _ _
    rw [primary_cov_entry,primary_cov_entry,zeroC]
    simp only [if_true,Matrix.zero_apply,mul_zero,zero_add,odd_basis_constant]
    rw [div_mul_div_comm,Real.mul_self_sqrt hN.le]
    dsimp only [N] at hN ⊢
    field_simp
    ring
  exact E ▸ hentry

/-- Uniform within-group limiting comparison including zero diffuse mass.
The residual covariance entry may approach any point in the permitted
interval; the inequality is independent of the chosen pair of rows. -/
theorem primary_same_group_merit {a u c x : ℝ} (hc : 0≤c) (hca : c≤a)
    (hu : 0≤u) (hua : u≤a) (hx : |x|≤u) :
    (a+u)*((c+u)^2-(c+x)^2)≤4*a*u*(c+u) := by
  by_cases hcu : c≤u
  · have H := mul_le_mul_of_nonneg_left (show c+u≤2*u by linarith) (show 0≤a+u by linarith)
    have H' : (a+u)*2*u≤4*a*u := by nlinarith only [mul_nonneg (sub_nonneg.mpr hua) hu]
    have HL : (a+u)*(c+u)≤4*a*u := by linarith only [H,H']
    have HH := mul_le_mul_of_nonneg_right HL (add_nonneg hc hu)
    nlinarith only [HH,mul_nonneg (show 0≤a+u by linarith) (sq_nonneg (c+x))]
  · obtain ⟨lo,_⟩ := abs_le.mp hx
    have hs : (c-u)^2≤(c+x)^2 := by
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    have hdet : (c+u)^2-(c+x)^2≤4*c*u := by nlinarith only [hs]
    have H := mul_le_mul_of_nonneg_left hdet (show 0≤a+u by linarith)
    nlinarith only [H,mul_nonneg (sub_nonneg.mpr hca) (sq_nonneg u)]

end VolumePaper.PairEnd
