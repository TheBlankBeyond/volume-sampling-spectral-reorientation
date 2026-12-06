import VolumePaper.MultiEndWishartTrialPower
import VolumePaper.MultiEndWishartGeometricMass
import VolumePaper.MultiEndWishartGeometricFlux

namespace VolumePaper.MultiEnd
open Finset Real
open scoped BigOperators

theorem chi_path_nominal {s r i j : ℕ} (jr : j<r) :
    chiPathLog (chiNominal s r) (offNominal r) i j=
      chiPathLog (fun k=>sqrt ((r:ℝ)+s-k)) (fun k=>sqrt ((r:ℝ)-(k+1))) i j := by
  have dc (k : ℕ) (h : k<r) : chiNominal s r k=sqrt ((r:ℝ)+s-k) := by
    rw [chiNominal,chiDF,Nat.cast_sub (by omega),Nat.cast_add,add_comm (s:ℝ)]
  have uc (k : ℕ) (h : k<r) : offNominal r k=sqrt ((r:ℝ)-(k+1)) := by
    rw [offNominal,offDF,Nat.cast_sub (by omega),Nat.cast_add_one]
  rw [chiPathLog,chiPathLog,dc j jr]
  congr 1
  apply sum_congr rfl
  intro k mem
  have fit : i+k<r := by have h := mem_range.mp mem; omega
  rw [dc _ fit,uc _ fit]

noncomputable def geometricWindow {r : ℕ} (s : ℕ) (A : Finset (Fin r)) (L : ℕ) (q : ℝ)
    (i j : Fin r) : ℝ := if i∈A ∧ i≤j ∧ j.val < i.val+L then (1/((r:ℝ)+s-i.val))*q^(j.val-i.val) else 0

theorem geometric_window_nonnegative {r : ℕ} (s : ℕ) (A : Finset (Fin r)) (L : ℕ) {q : ℝ} (qn : 0≤q) (i j : Fin r) :
    0≤geometricWindow s A L q i j := by
  unfold geometricWindow
  split_ifs
  · have dp : (i.val:ℝ)<r+s := by exact_mod_cast (by omega : i.val<r+s)
    positivity
  · rfl

private theorem window_row_sum {r i L : ℕ} (le : i+L≤r) (F : ℕ→ℝ) :
    (∑j : Fin r,if i≤j.val ∧ j.val < i+L then F (j.val-i) else 0)=∑j∈range L,F j := by
  rw [Fin.sum_univ_eq_sum_range (fun j=>if i≤j ∧ j < i+L then F (j-i) else 0) r,←sum_filter]
  have eq : (range r).filter (fun j=>i≤j ∧ j < i+L)=Ico i (i+L) := by ext j; simp; omega
  rw [eq,sum_Ico_eq_sum_range]
  simp

/-- A deterministic lower bound for the full entropy tangent of a
geometric window. Each admissible start position contributes its full
length-L profile inside the ambient rectangular Gaussian block. -/
theorem geometric_window_tangent_floor {s r a b L : ℕ} (A : Finset (Fin r))
    (starts : ∀i∈A,a ≤ i.val ∧ i.val+L≤b) (br : b<r) {δ q : ℝ} (dn : 0≤δ) (dl : δ≤1) (qp : 0<q) (ql : q<1)
    (small : L*((s:ℝ)/((r:ℝ)-b))≤δ) (ar : a<r) :
    (A.card:ℝ)*((1-δ)/((r:ℝ)+s-a))*(∑j∈range L,q^j*(1+(1-q)*j))≤
      wishartTraceTangent (geometricWindow s A L q) (chiNominal s r) (offNominal r) := by
  let w := geometricWindow s A L q
  let h (j : ℕ) := (1-δ)/((r:ℝ)+s-a)*(q^j*(1+(1-q)*j))
  have row (i : Fin r) : (if i∈A then ∑j∈range L,h j else 0)≤∑j : Fin r,
      if i≤j then w i j*(1+chiPathLog (chiNominal s r) (offNominal r) i.val j.val-log (w i j)) else 0 := by
    by_cases hi : i∈A
    · rw [if_pos hi,←window_row_sum (show i.val+L≤r by have := (starts i hi).2; omega) h]
      apply sum_le_sum
      intro j _
      by_cases live : i.val≤j.val ∧ j.val < i.val+L
      · have ij : i≤j := live.1
        rw [if_pos live,if_pos ij]
        have entry : w i j=(1/((r:ℝ)+s-i.val))*q^(j.val-i.val) := if_pos ⟨hi,ij,live.2⟩
        rw [entry,chi_path_nominal j.isLt]
        have f := reference_geometric_tangent_floor (s:=s) (r:=r) live.1 j.isLt qp
        have den : 0<(r:ℝ)-b := sub_pos.mpr (by exact_mod_cast br)
        have jb : (j.val:ℝ)≤b := by exact_mod_cast (by have := (starts i hi).2; omega : j.val≤b)
        have cost := div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) s) den (by linarith : (r:ℝ)-b≤(r:ℝ)-j.val)
        have span : ((j.val-i.val:ℕ):ℝ)≤L := by exact_mod_cast (by omega : j.val-i.val≤L)
        have penalty := (mul_le_mul span cost (div_nonneg (Nat.cast_nonneg _) (by linarith only [den,jb])) (Nat.cast_nonneg _)).trans small
        have len : 0≤(1-q)*((j.val-i.val:ℕ):ℝ) := by positivity
        have bnd : (1-δ)*(1+(1-q)*(j.val-i.val:ℕ))≤
            1+chiPathLog (fun k=>sqrt ((r:ℝ)+s-k)) (fun k=>sqrt ((r:ℝ)-(k+1))) i.val j.val-
              log ((1/((r:ℝ)+s-i.val))*q^(j.val-i.val)) := by
          linarith only [f,penalty,mul_nonneg dn len]
        have ai : (a:ℝ) ≤ i.val := by exact_mod_cast (starts i hi).1
        have iden : 0<(r:ℝ)+s-i.val := sub_pos.mpr (by exact_mod_cast (by omega : i.val<r+s))
        have idn := one_div_le_one_div_of_le iden (by linarith : (r:ℝ)+s-i.val≤(r:ℝ)+s-a)
        dsimp only [h]
        calc
          _ = (1/((r:ℝ)+s-a)*q^(j.val-i.val))*((1-δ)*(1+(1-q)*(j.val-i.val:ℕ))) := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right idn (by positivity)) bnd
            (mul_nonneg (sub_nonneg.mpr dl) (by linarith only [len])) (by positivity)
      · have dead : w i j=0 := if_neg (fun ht=>live ⟨ht.2.1,ht.2.2⟩)
        change ¬(i≤j ∧ j.val < i.val+L) at live
        simp [live,dead]
    · simp [hi,w,geometricWindow]
  have total := sum_le_sum (s:=univ) (fun i _=>row i)
  simp only [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul] at total
  dsimp only [h] at total
  rw [←mul_sum] at total
  simpa only [mul_assoc,wishartTraceTangent,←sum_filter,w] using total

#print axioms geometric_window_tangent_floor
end VolumePaper.MultiEnd


