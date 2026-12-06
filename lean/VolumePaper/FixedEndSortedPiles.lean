import VolumePaper.FixedEndPacking
import Mathlib.Algebra.BigOperators.Fin

namespace VolumePaper.FixedEnd
open Finset
open scoped BigOperators

private theorem prefix_succ {n : ℕ} (w : Fin n → ℝ) (i : ℕ) :
    weightPrefix w (i+1) = weightPrefix w i + if hi : i<n then w ⟨i,hi⟩ else 0 := by
  simp [weightPrefix,sum_range_succ]

private theorem prefix_zero {n : ℕ} (w : Fin n → ℝ) : weightPrefix w 0=0 := by
  simp [weightPrefix]

private theorem prefix_mono {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i,0≤w i) :
    Monotone (weightPrefix w) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [prefix_succ]
  exact le_add_of_nonneg_right (by split_ifs <;> simp [hw])

private theorem prefix_add {n : ℕ} (w : Fin n → ℝ) (l d : ℕ) (hle : l+d≤n) :
    weightPrefix w (l+d) = weightPrefix w l +
      ∑ j : Fin d,w ⟨l+j.val,by have := j.isLt; omega⟩ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ,prefix_succ,dif_pos (by omega),Fin.sum_univ_castSucc]
    rw [ih (by omega)]
    simp only [Fin.val_castSucc,Fin.val_last,add_assoc]

private theorem prefix_all {n : ℕ} (w : Fin n → ℝ) :
    weightPrefix w n=∑ i,w i := by
  simpa [prefix_zero] using prefix_add w 0 n (by simp)

/-- If the first m eigenvalue labels are signal slots, the ordered
remaining weights can be partitioned into m sorted contrast piles,
with each pile mass within A of its prescribed fraction of the total.
This gives a physical equivalence, so neither surplus nor missing axes
are needed. -/
theorem sorted_contrast_piles {m q : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i,0≤p i) (hpsum : ∑ i,p i=1)
    (w : Fin q → ℝ) (hw : ∀ j,0<w j) (horder : Antitone w)
    (A : ℝ) (hA : 0≤A) (hwA : ∀ j,w j≤A) :
    ∃ (d : Fin m → ℕ) (f : (Σ i, Fin (d i)) ≃ Fin q)
      (e : (Fin m ⊕ (Σ i, Fin (d i))) ≃ Fin (m+q)),
      (∀ j : Fin m, e (.inl j)=j.castAdd q) ∧
      (∀ i j, e (.inr ⟨i,j⟩)=(f ⟨i,j⟩).natAdd m) ∧
      (∀ i, Antitone (fun j : Fin (d i) => w (f ⟨i,j⟩))) ∧
      ∀ i, |(∑ j : Fin (d i),w (f ⟨i,j⟩))-p i*(∑ j,w j)|≤A := by
  let M := ∑ j,w j
  have hM : 0≤M := sum_nonneg (fun i _ => (hw i).le)
  let P (i : Fin (m+1)) := weightPrefix p i.val * M
  have mon : Monotone P := fun i j h => mul_le_mul_of_nonneg_right
    ((prefix_mono p hp) h) hM
  have first : P 0=0 := by simp [P,prefix_zero]
  have last : P (Fin.last m)=weightPrefix w q := by simp [P,prefix_all,hpsum,M]
  obtain ⟨cut,hc,h0,hn,rangeCut,error⟩ := cumulative_quota_cuts w A hA hw hwA P mon first last
  let d (i : Fin m) := cut i.succ-cut i.castSucc
  obtain ⟨f,hf⟩ := cut_axis_equivalence cut hc h0 hn
  let e : (Fin m ⊕ (Σ i, Fin (d i))) ≃ Fin (m+q) :=
    (Equiv.sumCongr (Equiv.refl _) f).trans finSumFinEquiv
  refine ⟨d,f,e,fun _ => rfl,fun _ _ => rfl,?_,?_⟩
  · intro i a b hab
    apply horder
    change (f ⟨i,a⟩).val ≤ (f ⟨i,b⟩).val
    rw [hf,hf]
    exact Nat.add_le_add_left hab _
  · intro i
    have ht : P i.succ-P i.castSucc=p i*M := by
      change weightPrefix p (i.val+1)*M-weightPrefix p i.val*M=_
      rw [prefix_succ,dif_pos i.isLt]
      ring
    have hm := hc (show i.castSucc ≤ i.succ by change i.val ≤ i.val+1; omega)
    have hsum : (∑ j : Fin (d i),w (f ⟨i,j⟩)) =
        weightPrefix w (cut i.succ)-weightPrefix w (cut i.castSucc) := by
      have hA := prefix_add w (cut i.castSucc) (d i) (by
        dsimp [d]
        have := (rangeCut i.succ).1
        omega)
      have hcut : cut i.castSucc+d i=cut i.succ := by dsimp [d]; omega
      have hP := (congrArg (weightPrefix w) hcut).symm.trans hA
      rw [hP]
      have ef : (∑ j : Fin (d i),w (f ⟨i,j⟩)) =
          ∑ j : Fin (d i),w ⟨cut i.castSucc+j.val,by
            have := j.isLt
            have := (rangeCut i.succ).1
            dsimp [d] at *
            omega⟩ := by
        apply sum_congr rfl
        intro j _
        exact congrArg w (Fin.ext (hf i j))
      rw [ef]
      ring
    rw [hsum,←ht]
    exact error i.castSucc i.succ

#print axioms sorted_contrast_piles
end VolumePaper.FixedEnd
