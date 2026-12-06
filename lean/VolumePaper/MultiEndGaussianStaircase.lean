import VolumePaper.MultiEndGaussianBidiagonalBlock
import VolumePaper.MultiEndBidiagonalGap

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

def startSequence (a : ℝ) (f : ℕ→ℝ) : ℕ→ℝ
  | 0 => a
  | n+1 => f n

def gaussianStaircase (s r : ℕ) (d u : ℕ→ℝ) : RMat (s+r) r := fun i j =>
  (if i.val=j.val then d i.val else 0)+(if i.val+1=j.val then u i.val else 0)

theorem staircase_successor (s r : ℕ) (a b : ℝ) (d u : ℕ→ℝ) :
    guardedBlock a (axisColumn r b) (gaussianStaircase s r d u)=
      gaussianStaircase s (r+1) (startSequence a d) (startSequence b u) := by
  ext i j
  refine Fin.cases ?_ (fun l => ?_) i <;> refine Fin.cases ?_ (fun h => ?_) j <;>
    simp [guardedBlock,gaussianStaircase,startSequence,axisColumn,eq_comm]

/-- On each row except the last, multiplication by the staircase picks
its diagonal coordinate and the next coordinate. -/
theorem staircase_mulVec_before (s r : ℕ) (d u : ℕ→ℝ) (x : Fin (r+1)→ℝ) (i : Fin r) :
    (gaussianStaircase s (r+1) d u *ᵥ x) (i.castSucc.castLE (by omega))=
      d i.val*x i.castSucc+u i.val*x i.succ := by
  simp only [mulVec,dotProduct,gaussianStaircase,Fin.coe_castLE,Fin.val_castSucc,add_mul,sum_add_distrib,
    ite_mul,zero_mul]
  have a (j : Fin (r+1)) : i.val=j.val ↔ j=i.castSucc := by simp [Fin.ext_iff,eq_comm]
  have b (j : Fin (r+1)) : i.val+1=j.val ↔ j=i.succ := by simp [Fin.ext_iff,eq_comm]
  simp [a,b]

theorem staircase_mulVec_last (s r : ℕ) (d u : ℕ→ℝ) (x : Fin (r+1)→ℝ) :
    (gaussianStaircase s (r+1) d u *ᵥ x) ((Fin.last r).castLE (by omega))=d r*x (Fin.last r) := by
  simp only [mulVec,dotProduct,gaussianStaircase,Fin.coe_castLE,Fin.val_last,add_mul,sum_add_distrib,
    ite_mul,zero_mul]
  have a (j : Fin (r+1)) : r=j.val ↔ j=Fin.last r := by simp [Fin.ext_iff,eq_comm]
  have b (j : Fin (r+1)) : r+1≠j.val := by omega
  simp [a,b]

theorem staircase_pairing (s r : ℕ) (d u : ℕ→ℝ) (x : Fin (r+1)→ℝ) :
    (∑i : Fin (r+1),x i*((gaussianStaircase s (r+1) d u)*ᵥx) (i.castLE (by omega)))=
      (∑i,d i.val*x i^2)+∑i : Fin r,u i.val*x i.castSucc*x i.succ := by
  rw [Fin.sum_univ_castSucc (fun i : Fin (r+1) => x i*_),Fin.sum_univ_castSucc (fun i : Fin (r+1) => d i.val*x i^2)]
  simp_rw [staircase_mulVec_before,staircase_mulVec_last,mul_add]
  rw [sum_add_distrib]
  simp [pow_two,mul_assoc,mul_comm,mul_left_comm,add_assoc,add_comm,add_left_comm]

theorem staircase_energy {r : ℕ} {c : ℝ} (cn : 0≤c) (valid : 0≤Real.sqrt (r+1:ℕ)-2*c) (d u : ℕ→ℝ)
    (diag : ∀i<r+1,Real.sqrt ((4*(r+1)-i:ℕ):ℝ)-c≤d i)
    (un : ∀i<r,0≤u i) (up : ∀i<r,u i≤Real.sqrt ((r-i:ℕ):ℝ)+c)
    (x : Fin (r+1)→ℝ) :
    (Real.sqrt (r+1:ℕ)-2*c)^2*(∑i,x i^2)≤
      ∑i,((gaussianStaircase (3*(r+1)) (r+1) d u)*ᵥx) i^2 := by
  let z := (gaussianStaircase (3*(r+1)) (r+1) d u)*ᵥx
  let E := ∑i,x i^2
  let a := Real.sqrt (r+1:ℕ)-2*c
  let emb : Fin (r+1) ↪ Fin (3*(r+1)+(r+1)) := Fin.castLEEmb (by omega)
  let w := fun i => z (emb i)
  have lb : a*E≤∑i,x i*w i := by
    rw [show (∑i,x i*w i)=(∑i,d i.val*x i^2)+∑i : Fin r,u i.val*x i.castSucc*x i.succ from staircase_pairing _ _ d u x]
    exact gaussian_bidiagonal_form cn (fun i=>d i.val) (fun i=>u i.val)
      (fun i=>un i.val i.isLt) (fun i=>diag i.val i.isLt) (fun i=>up i.val i.isLt) x
  have E0 : 0≤E := sum_nonneg (fun _ _ => sq_nonneg _)
  have C := sum_mul_sq_le_sq_mul_sq (s:=univ) x w
  have sq := pow_le_pow_left₀ (mul_nonneg valid E0) lb 2
  have sumle : (∑i,w i^2)≤∑i,z i^2 := by
    calc
      (∑i,w i^2) = ∑i∈univ.map emb,z i^2 := by rw [sum_map]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  by_cases positive : 0<E
  · have e : a^2*E≤∑i,w i^2 := by
      apply le_of_mul_le_mul_left (a:=E) _ positive
      change (∑i,x i*w i)^2≤E*∑i,w i^2 at C
      nlinarith only [sq,C]
    exact e.trans sumle
  · have ez : E=0 := le_antisymm (le_of_not_gt positive) E0
    change a^2*E≤∑i,z i^2
    rw [ez,mul_zero]
    exact sum_nonneg (fun _ _ => sq_nonneg _)

#print axioms staircase_energy
end VolumePaper.MultiEnd
