import VolumePaper.DetFourTensor
import Mathlib.Analysis.Matrix.Order

namespace VolumePaper.DetFour
open VolumePaper.Model Matrix Finset Filter
open scoped BigOperators Topology MatrixOrder
noncomputable section

def scaleRow {n d : ℕ} (X : RMat n d) (i : Fin n) (r : ℝ) : RMat n d :=
  fun j l => (if j = i then r else 1) * X j l

/-- A physical row rescaling acts on the Gram minor by exactly r² on its support. -/
theorem mass_scaleRow {n d : ℕ} (X : RMat n d) (i : Fin n) (r : ℝ) (J : Labels n) :
    mass (scaleRow X i r) J = (if i ∈ J then r^2 else 1) * mass X J := by
  let D : Matrix J J ℝ := diagonal (fun j : J => if (j:Fin n)=i then r else 1)
  have hrow : rows (scaleRow X i r) J = D * rows X J := by
    ext j l
    simp [D,diagonal_mul,rows,scaleRow]
  have hD : D.det = if i ∈ J then r else 1 := by
    rw [show D = diagonal (fun j : J => if (j:Fin n)=i then r else 1) from rfl,det_diagonal]
    by_cases hi : i ∈ J
    · let j : J := ⟨i,hi⟩
      have he (k : J) : ((k:Fin n) = i) ↔ k = j := by simp [j,Subtype.ext_iff]
      simp [he,hi]
    · have he (k : J) : (k:Fin n) ≠ i := by rintro rfl; exact hi k.property
      simp [he,hi]
  have hg : gram (scaleRow X i r) J = D * gram X J * D.transpose := by
    simp only [gram,hrow,transpose_mul,Matrix.mul_assoc]
  simp only [mass,hg,det_mul,det_transpose,hD]
  by_cases hi : i ∈ J <;> simp [hi] <;> ring

theorem scale_physical {n d : ℕ} (X : RMat n d) (i : Fin n) (t : ℝ) (ht : -1 ≤ t) :
    mass (scaleRow X i (Real.sqrt (1+t))) = scale i t (mass X) := by
  ext J
  rw [mass_scaleRow,Real.sq_sqrt (by linarith : 0 ≤ 1+t)]
  by_cases h : i ∈ J <;> simp [scale,h]

/-- Right-changing column coordinates multiplies every maximal squared minor
by the same factor, even at singular inputs. -/
theorem mass_mul_right {n d : ℕ} (X : RMat n d) (T : Square d) (J : Labels n)
    (hJ : J.card=d) :
    mass (X*T) J = mass X J * T.det ^ 2 := by
  let e : J ≃ Fin d := Fintype.equivOfCardEq (by simp [hJ])
  have hr : rows (X*T) J = rows X J * T := by rfl
  have hmul : ((rows X J * T).submatrix id e) =
      ((rows X J).submatrix id e) * (T.submatrix e e) := by
    rw [submatrix_mul_equiv]
  rw [mass_square _ _ e,mass_square _ _ e,hr,hmul,det_mul,det_submatrix_equiv_self,mul_pow]

/-- A full-column-rank real input can be whitened by an invertible common
right transformation without changing the normalized determinant tensor. -/
theorem whiten {n d : ℕ} (X : RMat n d) (h : (X.transpose * X).det ≠ 0) :
    ∃ T : Square d, T.det ≠ 0 ∧ Parseval (X*T) := by
  have hp : (X.transpose * X).PosSemidef := by simpa using Matrix.posSemidef_conjTranspose_mul_self X
  obtain ⟨S,hS⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  have he : X.transpose * X = S.transpose * S := by simpa using hS
  have hdet : S.det ≠ 0 := by
    rw [he,det_mul,det_transpose] at h
    exact (mul_ne_zero_iff.mp h).1
  have hunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨S⁻¹, by simp [hdet], ?_⟩
  unfold Parseval
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc X.transpose X,he,Matrix.mul_assoc S.transpose S,
    Matrix.mul_nonsing_inv _ hunit,Matrix.mul_one,← transpose_mul,
    Matrix.mul_nonsing_inv _ hunit,transpose_one]

/-- The stationarity identity at a physical tensor attaining a global Rayleigh
bound over raw inputs. No simplicity or differentiability of the top eigenvalue
is assumed. -/
theorem physical_stationary_row {n d : ℕ} (X : RMat n d) (f : Fin n → ℝ) (i : Fin n)
    (a : ℝ) (bound : ∀ Y : RMat n d,
      rayNumerator d (mass Y) f ≤ a * (d * energy d (mass Y)))
    (attains : rayNumerator d (mass X) f = a * (d * energy d (mass X))) :
    a * (d * siteEnergy d (mass X) i) =
      siteTail d (mass X) f i +
        f i * ∑ H ∈ layer n (d-1), flatten (mass X) i H * contract (mass X) f H := by
  apply stationary_row
  have zeroChange : scale i 0 (mass X) = mass X := by ext J; simp [scale]
  filter_upwards [lt_mem_nhds (show (-1:ℝ)<0 by norm_num)] with t ht
  simp only [zeroChange,attains,sub_self]
  rw [← scale_physical X i t ht.le]
  exact sub_nonpos.mpr (bound _)

end
end VolumePaper.DetFour

