import VolumePaper.PairEndDirectCorrection
import Mathlib.Algebra.BigOperators.Field

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators
noncomputable section

def pairWeight {ι : Type*} (u v : ι→ℝ) (i j : ι) : ℝ := (u i*v j-u j*v i)^2

def twoRowMoment {ι : Type*} [Fintype ι] (u v w : ι→ℝ) : Square 2 :=
  !![∑ i,w i*(u i)^2, ∑ i,w i*u i*v i;
     ∑ i,w i*u i*v i, ∑ i,w i*(v i)^2]

/-- Exact determinant normalization, retaining ordered spectral labels.
The diagonal terms vanish and the two orders carry the same weight. -/
theorem two_row_moment_determinant {ι : Type*} [Fintype ι] (u v w : ι→ℝ) :
    2*(twoRowMoment u v w).det=∑i,∑j,w i*w j*pairWeight u v i j := by
  let A i := w i*(u i)^2
  let B i := w i*(v i)^2
  let C i := w i*u i*v i
  have z (i j) : w i*w j*pairWeight u v i j=A i*B j+B i*A j-2*(C i*C j) := by
    dsimp [pairWeight,A,B,C]
    ring
  simp_rw [z,sum_sub_distrib,sum_add_distrib]
  simp only [←mul_sum,←sum_mul]
  simp [twoRowMoment,Matrix.det_fin_two,A,B,C]
  ring

theorem two_row_moment_cofactor {ι : Type*} [Fintype ι] (u v w z : ι→ℝ) :
    ((twoRowMoment u v w).adjugate*twoRowMoment u v z).trace=
      ∑i,∑j,z i*w j*pairWeight u v i j := by
  let A (q : ι→ℝ) i := q i*(u i)^2
  let B (q : ι→ℝ) i := q i*(v i)^2
  let C (q : ι→ℝ) i := q i*u i*v i
  have f (i j) : z i*w j*pairWeight u v i j =
      A z i*B w j+B z i*A w j-2*(C z i*C w j) := by
    dsimp [pairWeight,A,B,C]
    ring
  simp_rw [f,sum_sub_distrib,sum_add_distrib]
  simp only [←mul_sum,←sum_mul]
  simp [twoRowMoment,Matrix.adjugate_fin_two,Matrix.trace_fin_two,Matrix.mul_apply,
    Fin.sum_univ_two,A,B,C]
  ring

theorem two_row_residual_polynomial {ι : Type*} [Fintype ι] (u v w : ι→ℝ) (T : ℝ)
    (hn : (twoRowMoment u v w).det≠0) :
    T-((twoRowMoment u v w)⁻¹*twoRowMoment u v (fun i => (w i)^2)).trace =
      (∑i,∑j,w i*w j*pairWeight u v i j*(T-w i-w j))/
        (∑i,∑j,w i*w j*pairWeight u v i j) := by
  let M := twoRowMoment u v w
  let N := twoRowMoment u v (fun i => (w i)^2)
  let s (i j : ι) := w i*w j*pairWeight u v i j
  let D := ∑i,∑j,s i j
  let E := ∑i,∑j,s i j*w i
  have sym (i j) : s j i=s i j := by dsimp [s,pairWeight]; ring
  have sq (i j) : s i j*w i=w i^2*w j*pairWeight u v i j := by dsimp [s]; ring
  have mt : (M.adjugate*N).trace=E := by
    dsimp only [M,N,E]
    rw [two_row_moment_cofactor]
    simp_rw [sq]
  have eq : (∑i,∑j,s i j*w j)=E := by rw [sum_comm]; simp only [sym,E]
  have Es : (∑i,(∑j,s i j)*w i)=E := by
    dsimp [E]
    exact sum_congr rfl (fun i _ => by rw [sum_mul])
  have num : (∑i,∑j,s i j*(T-w i-w j))=D*T-2*E := by
    simp_rw [mul_sub,sum_sub_distrib,←sum_mul]
    rw [eq,Es]
    change D*T-E-E=D*T-2*E
    ring
  have det : 2*M.det=D := two_row_moment_determinant u v w
  have dn : D≠0 := det ▸ mul_ne_zero (by norm_num) hn
  change T-(M⁻¹*N).trace=(∑i,∑j,s i j*(T-w i-w j))/D
  rw [Matrix.inv_def,Matrix.smul_mul,Matrix.trace_smul,Ring.inverse_eq_inv',smul_eq_mul,mt,num,←det]
  have mn : M.det≠0 := hn
  field_simp [mn]

#print axioms two_row_residual_polynomial
end
end VolumePaper.PairEnd
