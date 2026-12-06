import VolumePaper.FixedEndBands
import Mathlib.Data.Nat.Log

namespace VolumePaper.FixedEnd
open Finset VolumePaper.Model
noncomputable section

/-- A large, nearly full active block whose size is a bounded multiple
of a dyadic row-block order. The reserve is always nonempty. -/
theorem inverse_dyadic_active_size {n M H : ℕ} (m2 : 2≤M) (hm : M≤H)
    (room : 4*H≤n) :
    ∃ a h N A : ℕ,
      h∈Finset.Ico H (2*H) ∧ N=h*2^a ∧ N+A=n ∧ 0<N ∧ 0<A ∧
      n/M≤A ∧ A≤n/M+n/H := by
  let q := n-n/M
  have mpos : 0<M := by omega
  have hp : 0<H := by omega
  have five : n/M≤n/2 := Nat.div_le_div_left m2 (by decide)
  have halfq : n/2≤q := by dsimp [q]; omega
  have Q : H≤q := by
    have e : 2*H≤n/2 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    exact (show H≤2*H by omega).trans (e.trans halfq)
  let a := Nat.log 2 (q/H)
  let L := 2^a
  have Lp : 0<L := pow_pos (by decide) _
  have qh : 0<q/H := (Nat.div_pos Q hp)
  have lower : L≤q/H := Nat.pow_log_le_self 2 (Nat.ne_of_gt qh)
  have upper : q/H<2*L := by
    simpa [L,a,pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) (q/H)
  have low : L*H≤q := (Nat.le_div_iff_mul_le hp).mp lower
  have up : q<2*L*H := (Nat.div_lt_iff_lt_mul hp).mp upper
  let h := q/L
  let N := h*L
  let A := n-N
  have hl : H≤h := (Nat.le_div_iff_mul_le Lp).mpr (by simpa [mul_comm] using low)
  have hu : h<2*H := by
    apply (Nat.div_lt_iff_lt_mul Lp).mpr
    calc
      q < 2*L*H := up
      _ = (2*H)*L := by ring
  have NZ : N≤q := Nat.div_mul_le_self _ _
  have Nq : q<N+L := by
    have := Nat.mod_lt q Lp
    have e := Nat.mod_add_div q L
    dsimp [N,h]
    nlinarith only [this,e]
  have LN : L≤n/H := lower.trans (Nat.div_le_div_right (Nat.sub_le _ _))
  have less : q<n := by
    dsimp [q]
    have : 0<n/M := Nat.div_pos (by omega) mpos
    omega
  have pn : 0<N := Nat.mul_pos (by omega) Lp
  refine ⟨a,h,N,A,Finset.mem_Ico.mpr ⟨hl,hu⟩,rfl,by dsimp [A]; omega,pn,
    by dsimp [A]; omega,by dsimp [A,q] at *; omega,by dsimp [A,q] at *; omega⟩

end
end VolumePaper.FixedEnd
