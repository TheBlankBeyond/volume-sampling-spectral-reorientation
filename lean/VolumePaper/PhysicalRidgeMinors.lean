import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.Ring

/-! Principal-minor expansions over a commutative ring, including polynomial
rings used for the finite-frame determinant. -/
namespace VolumePaper.Ridge
open Matrix Polynomial Finset
open scoped BigOperators
noncomputable section
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

def minor (A : Matrix ι ι R) (s : Finset ι) : R :=
  (A.submatrix (Subtype.val : s → ι) Subtype.val).det

theorem det_pencil (A : Matrix ι ι R) (x y : R) :
    (x • A + y • (1 : Matrix ι ι R)).det =
    ∑ s : Finset ι, x ^ s.card * minor A s * y ^ sᶜ.card := by
  classical
  exact (Matrix.detRowAlternating.map_add_univ (x • A) (y • (1 : Matrix ι ι R))).trans (by
  apply sum_congr rfl
  intro s _
  let M : Matrix ι ι R := s.piecewise (x • A) (y • (1 : Matrix ι ι R))
  change M.det = _
  rw [Matrix.twoBlockTriangular_det M (· ∈ s)]
  · have h₁ : M.toSquareBlockProp (· ∈ s) = x • A.submatrix Subtype.val Subtype.val := by
      ext i j
      change (s.piecewise (x • A) (y • (1 : Matrix ι ι R)) i.val) j.val = _
      simp [i.property]
    have h₂ : M.toSquareBlockProp (fun i => i ∉ s) = y • 1 := by
      ext i j
      change (s.piecewise (x • A) (y • (1 : Matrix ι ι R)) i.val) j.val = _
      simp [i.property, Matrix.one_apply, Subtype.ext_iff]
    rw [h₁,h₂]
    simp only [Matrix.det_smul,Matrix.det_one,mul_one]
    have hcard : Fintype.card {i // i ∉ s} = sᶜ.card := by
      rw [Fintype.card_subtype]
      congr 1
      ext k
      simp
    simp [hcard, minor] <;> congr!
  · intro i hi j hj
    have hij : i ≠ j := fun e => hi (e ▸ hj)
    change (s.piecewise (x • A) (y • (1 : Matrix ι ι R)) i) j = _
    simp [hi, Matrix.one_apply, hij])


def minorSum (k : ℕ) (A : Matrix ι ι R) : R :=
  ∑ s : Finset ι with s.card = k, minor A s

theorem minor_map {S : Type*} [CommRing S] (f : R →+* S)
    (A : Matrix ι ι R) (s : Finset ι) :
    minor (A.map f) s = f (minor A s) := (f.map_det _).symm

theorem minorSum_coeff (k : ℕ) (A : Matrix ι ι R) :
    (1 + (X : R[X]) • A.map C).det.coeff k = minorSum k A := by
  classical
  rw [add_comm, ← one_smul R[X] (1 : Matrix ι ι R[X]), det_pencil]
  simp only [one_pow, mul_one, minor_map, finsetSum_coeff, coeff_X_pow_mul,
    coeff_C, minorSum, sum_filter]
  apply sum_congr rfl
  intro s _
  split_ifs <;> simp_all <;> omega

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem minorSum_mul_comm (A : Matrix ι κ R) (B : Matrix κ ι R) (k : ℕ) :
    minorSum k (A * B) = minorSum k (B * A) := by
  rw [← minorSum_coeff, ← minorSum_coeff]
  have h := Matrix.det_one_add_mul_comm ((X : R[X]) • A.map C) (B.map C)
  simpa only [Matrix.smul_mul,Matrix.mul_smul, ← Matrix.map_mul] using
    congrArg (fun p : R[X] => p.coeff k) h

theorem minor_diagonal_mul (a : ι → R) (A : Matrix ι ι R) (s : Finset ι) :
    minor (diagonal a * A) s = (∏ i ∈ s, a i) * minor A s := by
  have h : (diagonal a * A).submatrix (Subtype.val : s → ι) Subtype.val =
      diagonal (fun i : s => a i.val) * A.submatrix Subtype.val Subtype.val := by
    ext i j
    simp [Matrix.diagonal_mul]
  rw [minor,h,det_mul,det_diagonal,prod_coe_sort,minor]

theorem minorSum_weighted_gram (U : Matrix ι κ R) (a : ι → R) (k : ℕ) :
    minorSum k (U.transpose * diagonal a * U) =
      ∑ s : Finset ι with s.card = k, (∏ i ∈ s, a i) * minor (U * U.transpose) s := by
  rw [Matrix.mul_assoc, minorSum_mul_comm, Matrix.mul_assoc]
  simp [minorSum, minor_diagonal_mul]

theorem minorSum_top (A : Matrix ι ι R) : minorSum (Fintype.card ι) A = A.det := by
  classical
  rw [minorSum, sum_eq_single (univ : Finset ι)]
  · let e : (univ : Finset ι) ≃ ι :=
        ⟨Subtype.val, fun i => ⟨i, mem_univ i⟩, fun _ => rfl, fun _ => rfl⟩
    exact Matrix.det_submatrix_equiv_self e A
  · intro t ht h
    exact (h ((card_eq_iff_eq_univ t).mp (mem_filter.mp ht).2)).elim
  · simp


def pencilPoly (A : Matrix ι ι R) : R[X] :=
  (A.map (C : R → R[X]) + (X : R[X]) • (1 : Matrix ι ι R[X])).det

theorem pencilPoly_eval (A : Matrix ι ι R) (t : R) :
    (pencilPoly A).eval t = (A + t • (1 : Matrix ι ι R)).det := by
  change (evalRingHom t) _ = _
  rw [pencilPoly, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

theorem pencilPoly_coeff_one (A : Matrix ι ι R) (hd : 0 < Fintype.card ι) :
    (pencilPoly A).coeff 1 = minorSum (Fintype.card ι - 1) A := by
  classical
  rw [pencilPoly, ← one_smul R[X] (A.map C), det_pencil]
  simp only [one_pow,one_mul,minor_map,finsetSum_coeff,minorSum,sum_filter]
  apply sum_congr rfl
  intro s _
  have hs := s.card_le_univ
  simp only [Finset.card_compl, card_univ] at *
  by_cases h : s.card = Fintype.card ι - 1
  · have hh : Fintype.card ι - s.card = 1 := by omega
    simp [h, show Fintype.card ι - (Fintype.card ι - 1) = 1 by omega]
  · have hh : Fintype.card ι - s.card ≠ 1 := by omega
    simp [h, hh, coeff_X_pow, Ne.symm hh]

theorem pencilPoly_taylor (A : Matrix ι ι R) (t : R) :
    (pencilPoly A).taylor t = pencilPoly (A + t • (1 : Matrix ι ι R)) := by
  change (taylorAlgHom t) _ = _
  rw [pencilPoly, AlgHom.map_det]
  unfold pencilPoly
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply, taylorAlgHom, taylor_apply, add_comm, add_left_comm]

theorem pencilPoly_derivative_eval (A : Matrix ι ι R) (t : R) (hd : 0 < Fintype.card ι) :
    (pencilPoly A).derivative.eval t = minorSum (Fintype.card ι - 1) (A + t • 1) := by
  rw [← taylor_coeff_one, pencilPoly_taylor, pencilPoly_coeff_one _ hd]

end
end VolumePaper.Ridge
