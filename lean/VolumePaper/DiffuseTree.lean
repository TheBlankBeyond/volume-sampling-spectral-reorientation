import VolumePaper.DiffuseMean
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace VolumePaper.Diffuse
open Matrix Finset VolumePaper.Model
open scoped BigOperators
noncomputable section

def coord {n : ℕ} (O : Square n) (w : Fin n → ℝ) (j : Fin n) : ℝ :=
  ∑ i, O i j * w i

def count {n : ℕ} (w : Fin n → ℝ) : ℝ := ∑ i, if w i = 0 then 0 else 1

def energy {n : ℕ} (u : Fin n → ℝ) (O : Square (n+1)) (w : Fin (n+1) → ℝ) (b : ℝ) : ℝ :=
  b*(coord O w 0)^2 + ∑ i, u i*(coord O w i.succ)^2

private theorem count_nonneg {n : ℕ} (w : Fin n → ℝ) : 0 ≤ count w :=
  sum_nonneg (fun i _ => by split <;> norm_num)

private theorem count_one {n : ℕ} (w : Fin n → ℝ) (h : w ≠ 0) : 1 ≤ count w := by
  classical
  have : ∃ i, w i ≠ 0 := by
    by_contra! hh
    exact h (funext hh)
  obtain ⟨i,hi⟩ := this
  simpa [count,hi] using (single_le_sum (s := (univ : Finset (Fin n)))
    (f := fun i => if w i=0 then (0:ℝ) else 1) (fun i _ => by dsimp only; split <;> norm_num) (mem_univ i))

private theorem join_energy (A B c E : ℝ) (hc : 0≤c) (hE : 0≤E) (hB : B^2≤c*E) :
    (A+B)^2 ≤ (1+c)*(A^2+E) := by
  by_cases hz : c=0
  · subst c
    have : B=0 := by nlinarith [sq_nonneg B]
    subst B
    nlinarith
  have hc' := lt_of_le_of_ne hc (Ne.symm hz)
  have H : 0 ≤ c*A^2+E-2*A*B := by
    by_contra! hh
    nlinarith only [mul_neg_of_pos_of_neg hc' hh,sq_nonneg (c*A-B),hB]
  nlinarith only [H,hB]

/-- Add a leaf to an orthogonal splitting tree. The first two columns span
the new leaf and the old head. All remaining columns belong to the old tail. -/
def join {n : ℕ} (P Q : ℝ) (O : Square (n+1)) : Square (n+2) :=
  fun i j => Fin.cases (Fin.cases P (Fin.cases Q (fun _ => 0)) j)
    (fun i' => Fin.cases (Q*O i' 0) (Fin.cases (-P*O i' 0) (fun t => O i' t.succ)) j) i

private theorem join_orthogonal {n : ℕ} (P Q : ℝ) (hPQ : P^2+Q^2=1)
    (O : Square (n+1)) (hO : Orthogonal O) : Orthogonal (join P Q O) := by
  have H := mul_eq_one_comm.mp (show Oᵀ*O=1 from hO)
  have row (i j : Fin (n+1)) :
      O i 0*O j 0 + ∑ t : Fin n, O i t.succ*O j t.succ = if i=j then 1 else 0 := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.one_apply,Fin.sum_univ_succ]
      using congrArg (fun M : Square (n+1) => M i j) H
  apply mul_eq_one_comm.mp
  ext i j
  change (∑ t, join P Q O i t * join P Q O j t) = if i=j then 1 else 0
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simpa [join,pow_two] using hPQ
  · simp only [join,Fin.cases_zero,Fin.cases_succ,zero_mul,Finset.sum_const_zero,add_zero,
      if_neg (Ne.symm j.succ_ne_zero)]; ring
  · simp only [join,Fin.cases_zero,Fin.cases_succ,mul_zero,Finset.sum_const_zero,add_zero,
      Fin.succ_ne_zero,if_false]; ring
  · simp only [join,Fin.cases_succ,Fin.cases_zero,Fin.succ_inj]
    have hh := row i j
    nlinarith only [hh,congrArg (fun z : ℝ => z*(O i 0*O j 0)) hPQ]

private theorem join_head {n : ℕ} (P Q : ℝ) (O : Square (n+1)) (w : Fin (n+2) → ℝ) :
    coord (join P Q O) w 0 = P*w 0 + Q*coord O (fun i => w i.succ) 0 := by
  simp [coord, Fin.sum_univ_succ (n := n+1),join,mul_assoc,Finset.mul_sum]

private theorem join_next {n : ℕ} (P Q : ℝ) (O : Square (n+1)) (w : Fin (n+2) → ℝ) :
    coord (join P Q O) w (Fin.succ 0) = Q*w 0 - P*coord O (fun i => w i.succ) 0 := by
  simp only [coord, Fin.sum_univ_succ (n := n+1),join,Fin.cases_zero,Fin.cases_succ,
    neg_mul,mul_assoc,Finset.mul_sum,Finset.sum_neg_distrib,sub_eq_add_neg]

private theorem join_rest {n : ℕ} (P Q : ℝ) (O : Square (n+1)) (w : Fin (n+2) → ℝ) (j : Fin n) :
    coord (join P Q O) w j.succ.succ = coord O (fun i => w i.succ) j.succ := by
  simp [coord, Fin.sum_univ_succ (n := n+1),join]

private theorem join_energy_eq {n : ℕ} (u : Fin (n+1) → ℝ) (P Q : ℝ) (hPQ : P^2+Q^2=1)
    (O : Square (n+1)) (w : Fin (n+2) → ℝ) :
    energy u (join P Q O) w (u 0) = u 0*(w 0)^2 +
      energy (fun j => u j.succ) O (fun i => w i.succ) (u 0) := by
  unfold energy
  rw [Fin.sum_univ_succ (n := n),join_head,join_next]
  simp only [join_rest]
  nlinarith only [congrArg (fun z : ℝ => z * u 0 *
    (w 0^2+(coord O (fun i => w i.succ) 0)^2)) hPQ]

/-- A real orthogonal orientation of the ordered tail controls every signed
linear combination in terms of its actual support, uniformly in the head level. -/
theorem protective_orientation (n : ℕ) (u : Fin n → ℝ) (hu : ∀ j, 0<u j) (hs : Antitone u) :
    ∃ O : Square (n+1), Orthogonal O ∧ ∀ (w : Fin (n+1) → ℝ) (b : ℝ),
      0≤b → (∀ i, u i≤b) →
      ((∑ i, u i)+b)*(coord O w 0)^2 ≤ count w * energy u O w b := by
  induction n with
  | zero =>
    refine ⟨1,by simp [Orthogonal,Parseval],?_⟩
    intro w b hb _
    by_cases h : w 0 = 0 <;> simp [count,energy,coord,h]
  | succ n ih =>
    let s := ∑ i : Fin n, u i.succ
    let t := u 0
    let L := t+(t+s)
    have ht : 0<t := hu 0
    have hS : 0≤s := sum_nonneg (fun i _ => (hu _).le)
    have hl : 0<L := by dsimp [L]; linarith
    let P := Real.sqrt t / Real.sqrt L
    let Q := Real.sqrt (t+s) / Real.sqrt L
    have hden := Real.sqrt_pos.mpr hl
    have hp2 : P^2=t/L := by dsimp only [P]; rw [div_pow,Real.sq_sqrt ht.le,Real.sq_sqrt hl.le]
    have hq2 : Q^2=(t+s)/L := by dsimp only [Q]; rw [div_pow,Real.sq_sqrt (by linarith),Real.sq_sqrt hl.le]
    have hpq : P^2+Q^2=1 := by rw [hp2,hq2,← add_div,← show L=t+(t+s) from rfl,div_self hl.ne']
    obtain ⟨O,ho,HH⟩ := ih (fun j => u j.succ) (fun j => hu _) (fun _ _ hij => hs (Fin.succ_le_succ_iff.mpr hij))
    refine ⟨join P Q O,join_orthogonal P Q hpq O ho,?_⟩
    intro w b hb hbound
    let v := fun i : Fin (n+1) => w i.succ
    let Y := coord O v 0
    let E := energy (fun j => u j.succ) O v t
    have hE : 0 ≤ E := add_nonneg (mul_nonneg ht.le (sq_nonneg _))
      (sum_nonneg (fun i _ => mul_nonneg (hu _).le (sq_nonneg _)))
    have Hchild : (s+t)*Y^2 ≤ count v * E :=
      HH v t ht.le (fun j => hs (Fin.zero_le _))
    have hb' : t≤b := hbound 0
    have scale : L*(P*w 0+Q*Y)^2 = (Real.sqrt t*w 0+Real.sqrt (t+s)*Y)^2 := by
      rw [← Real.sq_sqrt hl.le, ← mul_pow]
      congr 1
      dsimp [P,Q]
      field_simp
    have H : L*(coord (join P Q O) w 0)^2 ≤ count w * energy u (join P Q O) w t := by
      rw [join_head,join_energy_eq _ _ _ hpq]
      change L*(P*w 0+Q*Y)^2 ≤ count w*(t*w 0^2+E)
      rw [scale]
      have W : count w = (if w 0=0 then 0 else 1) + count v := by
        exact Fin.sum_univ_succ _
      rw [W]
      have eY : (Real.sqrt (t+s)*Y)^2 = (s+t)*Y^2 := by
        rw [mul_pow,Real.sq_sqrt (by linarith),add_comm t s]
      by_cases hz : w 0=0
      · simpa [hz,eY] using Hchild
      · have HH := join_energy (Real.sqrt t*w 0) (Real.sqrt (t+s)*Y) (count v) E
          (count_nonneg v) hE (eY ▸ Hchild)
        simpa [hz,mul_pow,Real.sq_sqrt ht.le] using HH
    rw [Fin.sum_univ_succ (n := n)]
    change ((t+s)+b)*_ ≤ _
    by_cases hz : w=0
    · subst w
      simp [coord,count,energy]
    have extra := mul_nonneg (mul_nonneg (sub_nonneg.mpr (count_one w hz)) (sub_nonneg.mpr hb'))
      (sq_nonneg (coord (join P Q O) w 0))
    dsimp only [L] at H
    unfold energy at H ⊢
    nlinarith only [H,extra]

#print axioms protective_orientation
end
end VolumePaper.Diffuse
