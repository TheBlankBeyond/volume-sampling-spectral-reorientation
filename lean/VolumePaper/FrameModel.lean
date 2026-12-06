import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Real.Archimedean

/-! Physical coordinates for the manuscript. Subsets are sets of labels, even
when two labeled rows carry the same vector. -/
namespace VolumePaper.Model

open Matrix Finset
open scoped BigOperators

abbrev RMat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
abbrev Square (n : ℕ) := RMat n n

def Parseval {n d : ℕ} (U : RMat n d) : Prop := U.transpose * U = 1

def Orthogonal {n : ℕ} (O : Square n) : Prop := Parseval O

def principal {n : ℕ} (A : Square n) (J : Finset (Fin n)) :
    Matrix J J ℝ :=
  A.submatrix Subtype.val Subtype.val

def rows {n d : ℕ} (U : RMat n d) (J : Finset (Fin n)) : Matrix J (Fin d) ℝ :=
  U.submatrix Subtype.val id

noncomputable def gram {n d : ℕ} (U : RMat n d) (J : Finset (Fin n)) :
    Matrix J J ℝ :=
  rows U J * (rows U J).transpose

noncomputable def basisCost {n d : ℕ} (U : RMat n d) : ℝ :=
  sInf {x | ∃ J : Finset (Fin n), J.card = d ∧ (gram U J).det ≠ 0 ∧
    x = (gram U J)⁻¹.trace}

noncomputable def B (n d : ℕ) : ℝ :=
  sSup {r | ∃ U : RMat n d, Parseval U ∧ r = basisCost U}

noncomputable def orientation {n : ℕ} (ev : Fin n → ℝ) (O : Square n) : Square n :=
  O * Matrix.diagonal ev * O.transpose

noncomputable def residual {n : ℕ} (K : Square n) (I : Finset (Fin n)) : ℝ :=
  (principal K⁻¹ Iᶜ)⁻¹.trace

noncomputable def x {n : ℕ} (ev : Fin n → ℝ) (k : ℕ) : ℝ :=
  sSup {r | ∃ O : Square n, Orthogonal O ∧
    r = sInf {v | ∃ I : Finset (Fin n), I.card = k ∧ v = residual (orientation ev O) I}}

noncomputable def elementary {n : ℕ} (ev : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ I, ev i

noncomputable def y {n : ℕ} (ev : Fin n → ℝ) (k : ℕ) : ℝ :=
  (k + 1 : ℝ) * elementary ev (k + 1) / elementary ev k

noncomputable def rho {n : ℕ} (ev : Fin n → ℝ) (k : ℕ) : ℝ :=
  x ev k / y ev k

noncomputable def C (n k : ℕ) : ℝ :=
  sInf {r | ∃ ev : Fin n → ℝ, (∀ i, 0 < ev i) ∧ r = rho ev k}

end VolumePaper.Model
