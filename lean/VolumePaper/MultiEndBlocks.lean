import VolumePaper.UniversalHarmonic
import Mathlib.Data.Matrix.Block

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Disjoint copies of a physical Parseval frame have the exact g-block
Gram after enumerating the product indices in physical finite dimensions. -/
noncomputable def copies {h t : ℕ} (g : ℕ) (U : RMat h t) : RMat (h*g) (t*g) :=
  (blockDiagonal (fun _ : Fin g => U)).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem copies_parseval {h t : ℕ} (g : ℕ) (U : RMat h t) (hp : Parseval U) :
    Parseval (copies g U) := by
  unfold Parseval copies
  rw [transpose_submatrix,submatrix_mul_equiv,blockDiagonal_transpose,←blockDiagonal_mul]
  have eq : (fun _ : Fin g => Uᵀ*U) = (1 : Fin g → Square t) :=
    funext fun _ => hp
  rw [eq,blockDiagonal_one]
  ext i j
  let e := (@finProdFinEquiv t g).symm
  change (if e i = e j then (1:ℝ) else 0) =
    if i=j then 1 else 0
  by_cases h : i=j <;> simp only [h,e.injective.eq_iff,if_true,if_false]

/-- At most l blocks can be deficient when at most l rows from a saturated
selection of g blocks of t rows have been lost. -/
theorem full_blocks_of_deficit {g t l : ℕ} (c : Fin g → ℕ)
    (hcap : ∀ i,c i≤t) (htotal : g*t ≤ (∑ i,c i)+l) :
    g-l ≤ (univ.filter fun i => c i=t).card := by
  classical
  let A := univ.filter fun i => c i=t
  have split := sum_add_sum_compl A c
  have eq : (∑ i ∈ A,c i) = A.card*t := by
    rw [sum_congr rfl (fun i hi => (mem_filter.mp hi).2 : ∀ i ∈ A,c i=t)]
    simp
  have bad : ∑ i ∈ Aᶜ, (c i+1) ≤ Aᶜ.card*t := by
    have H := sum_le_sum (s:=Aᶜ) (fun i hi => show c i+1≤t by
      have h := mem_compl.mp hi
      have hne : c i≠t := by simpa [A] using h
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (hcap i) hne))
    simpa using H
  rw [sum_add_distrib] at bad
  simp only [sum_const_nat,card_compl,Fintype.card_fin,mul_one] at bad
  have hc : A.card≤g := (card_le_univ A).trans_eq (Fintype.card_fin g)
  have mulsum : A.card*t + (g-A.card)*t = g*t := by
    rw [←add_mul,Nat.add_sub_of_le hc]
  change g-l ≤ A.card
  omega

/-- If all g direct-observation blocks span dimension t, every block has
at least t measurements. An excess of at most l leaves g-l square blocks. -/
theorem square_blocks_of_excess {g t l : ℕ} (c : Fin g → ℕ)
    (hbase : ∀ i,t≤c i) (htotal : (∑ i,c i) ≤ g*t+l) :
    g-l ≤ (univ.filter fun i => c i=t).card := by
  classical
  let A := univ.filter fun i => c i=t
  have split := sum_add_sum_compl A c
  have eq : (∑ i ∈ A,c i) = A.card*t := by
    rw [sum_congr rfl (fun i hi => (mem_filter.mp hi).2 : ∀ i ∈ A,c i=t)]
    simp
  have bad : Aᶜ.card*(t+1) ≤ ∑ i ∈ Aᶜ,c i := by
    have H := sum_le_sum (s:=Aᶜ) (fun i hi => show t+1≤c i by
      have h := mem_compl.mp hi
      have hne : c i≠t := by simpa [A] using h
      exact Nat.succ_le_of_lt (lt_of_le_of_ne (hbase i) hne.symm))
    simpa using H
  rw [card_compl,Fintype.card_fin,Nat.mul_succ] at bad
  have hc : A.card≤g := (card_le_univ A).trans_eq (Fintype.card_fin g)
  have mulsum : A.card*t + (g-A.card)*t = g*t := by
    rw [←add_mul,Nat.add_sub_of_le hc]
  change g-l ≤ A.card
  omega

#print axioms copies_parseval
#print axioms full_blocks_of_deficit
#print axioms square_blocks_of_excess
end VolumePaper.MultiEnd
