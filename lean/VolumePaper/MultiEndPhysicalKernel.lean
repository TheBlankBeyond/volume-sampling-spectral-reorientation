import VolumePaper.MultiEndFreeEstimator
import VolumePaper.MultiEndErrors

namespace VolumePaper.MultiEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators

/-- Actual physical measurement groups occurring once have independent
contrast variances. All other selected rows are granted freely wherever
their signal vanishes on V. No independence condition is imposed on
those other rows. -/
theorem physical_kernel_posterior {n t u r : ℕ} (w : Fin n → ℝ) (wp : ∀j,0<w j)
    (O : Square n) (I : Finset (Fin n)) (C : Matrix (Fin n) I ℝ)
    (d : Fin u → ℕ) (axes : Fin t ⊕ (Σ i,Fin (d i)) ↪ Fin n) (obs : Fin u ↪ I)
    (z : Fin u → ℝ) (D : RMat u t) (V : RMat t r) (pv : Parseval V)
    {L η : ℝ} (lp : 0<L) (np : 0<η)
    (prior : ∀j,L≤w (axes (.inl j)))
    (sig : ∀i j,O (obs i) (axes (.inl j))=z i*D i j)
    (kill : ∀x : I,x∉Set.range obs → ∀j,∑a,O x (axes (.inl a))*V a j=0)
    (sep : ∀i a (x : I),x≠obs i → O x (axes (.inr ⟨i,a⟩))=0)
    (var : ∀i,η*(z i)^2≤∑a,w (axes (.inr ⟨i,a⟩))*(O (obs i) (axes (.inr ⟨i,a⟩)))^2) :
    (L⁻¹ • (1 : Square r)+η⁻¹ • ((D*V)ᵀ*(D*V)))⁻¹.trace ≤
      ∑j : Fin t,∑k,w k*((if axes (.inl j)=k then 1 else 0)-
        ∑x : I,C (axes (.inl j)) x*O x k)^2 := by
  classical
  let head (j : Fin t) := axes (.inl j)
  let noise (i : Fin u) (a : Fin (d i)) := axes (.inr ⟨i,a⟩)
  let R : Matrix I (Fin t) ℝ := fun x j => O x (head j)
  let A : Matrix (Fin t) I ℝ := fun j x => C (head j) x
  let B : RMat t u := fun j i => A j (obs i)*z i
  let T := (1 : Square t)-A*R
  let cost (j : Fin t) (k : Fin n) := w k*((if head j=k then 1 else 0)-∑x : I,A j x*O x k)^2
  have agree : (A*R)*V=B*(D*V) := by
    rw [Matrix.mul_assoc]
    ext j a
    have short (x : I) (_ : x∈univ) (hx : x∉univ.map obs) : A j x*(R*V) x a=0 := by
      rw [show (R*V) x a=0 from kill x (by rintro ⟨i,rfl⟩; exact hx (mem_map.mpr ⟨i,mem_univ _,rfl⟩)) a,mul_zero]
    have eq := sum_subset (subset_univ (univ.map obs)) short
    simp only [sum_map] at eq
    rw [Matrix.mul_apply,←eq,Matrix.mul_apply]
    apply sum_congr rfl
    intro i _
    have eval : (R*V) (obs i) a=z i*(D*V) i a := by
      simp only [Matrix.mul_apply,R,head,sig,mul_assoc,Finset.mul_sum]
    rw [eval]
    exact (mul_assoc _ _ _).symm
  have left : Vᵀ*T*V=1-(Vᵀ*B)*(D*V) := by
    dsimp only [T]
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,show Vᵀ*V=1 from pv,Matrix.mul_assoc Vᵀ,
      agree,Matrix.mul_assoc]
  have est := kernel_estimator_cost V pv D B T left lp np
  have ht (j k : Fin t) : cost j (head k)=w (head k)*(T j k)^2 := by
    simp only [cost,head,axes.injective.eq_iff,Sum.inl.injEq]
    rfl
  have nt (j : Fin t) (i : Fin u) (a : Fin (d i)) :
      cost j (noise i a)=(A j (obs i))^2*(w (noise i a)*(O (obs i) (noise i a))^2) := by
    have neq : head j≠noise i a := by intro h; cases axes.injective h
    have sum : (∑x : I,A j x*O x (noise i a))=A j (obs i)*O (obs i) (noise i a) := by
      apply sum_eq_single (obs i)
      · intro x _ hx
        rw [show O x (noise i a)=0 from sep i a x hx,mul_zero]
      · simp
    dsimp only [cost]
    rw [if_neg neq,sum]
    ring
  apply est.trans
  change (∑j,(L • (T*Tᵀ)+η • (B*Bᵀ)) j j)≤∑j,∑k,cost j k
  apply sum_le_sum
  intro j _
  have heads := sum_le_sum (s:=univ) (fun k _ => mul_le_mul_of_nonneg_right (prior k) (sq_nonneg (T j k)))
  have one (i) : η*(B j i)^2≤∑a,cost j (noise i a) := by
    simp_rw [nt]
    rw [←mul_sum]
    dsimp only [B]
    calc
      _ = (A j (obs i))^2*(η*z i^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (var i) (sq_nonneg _)
  have hh : L*(T*Tᵀ) j j≤∑k,cost j (head k) := by
    simp_rw [ht]
    simpa [Matrix.mul_apply,Matrix.transpose_apply,pow_two,Finset.mul_sum] using heads
  have nn : η*(B*Bᵀ) j j≤∑i,∑a,cost j (noise i a) := by
    simpa [Matrix.mul_apply,Matrix.transpose_apply,pow_two,Finset.mul_sum] using
      (sum_le_sum (s:=univ) (fun i _ => one i))
  have inc := sum_le_sum_of_subset_of_nonneg (f:=cost j) (subset_univ (univ.map axes))
    (fun k _ _ => mul_nonneg (wp k).le (sq_nonneg _))
  rw [sum_map,Fintype.sum_sum_type,Fintype.sum_sigma] at inc
  exact (add_le_add hh nn).trans inc

#print axioms physical_kernel_posterior
end VolumePaper.MultiEnd
