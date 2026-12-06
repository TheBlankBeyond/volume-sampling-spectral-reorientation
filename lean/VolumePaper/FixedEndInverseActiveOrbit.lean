import VolumePaper.FixedEndInverseActiveEntries

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

/-- The inverse active block with supplied local contrast protectors.
The physical inverse spectrum is split exactly over the given axes. -/
theorem inverse_active_orbit_of_contrasts {h d n r : ℕ} (size : n=h*(d+1))
    (e : (Σ _i : Fin h,Fin (d+1)) ≃ Fin n) (f : (Fin h ⊕ (Σ _i : Fin h,Fin d)) ≃ Fin n)
    (idx : Fin r ↪ Fin h) (V : RMat h r) (hV : Parseval V)
    (v : Fin n → ℝ) (hv : ∀ k,0<v k) (B s η : ℝ) (hB : 0≤B)
    (hcoarse : ∀ i,i∉matchedPositions idx → v (f (.inl i))≤B) (room : (h:ℝ)*B≤η)
    (P : Fin h → Square (d+1)) (hP : ∀ i,Orthogonal (P i))
    (mean : ∀ i a,P i a 0=(Real.sqrt ((d+1:ℕ):ℝ))⁻¹)
    (diag : ∀ i a,(n:ℝ)*orientation (Fin.cons 0 (fun j : Fin d => v (f (.inr ⟨i,j⟩)))) (P i) a a≤
      s+η-(h:ℝ)*B)
    (lower : ∀ i a b,-η+(h:ℝ)*B≤
      (n:ℝ)*orientation (Fin.cons 0 (fun j : Fin d => v (f (.inr ⟨i,j⟩)))) (P i) a b) :
    ∃ (O D : Square n), Orthogonal O ∧
      (∀ i j a b,(n:ℝ)*orientation v O (e ⟨i,a⟩) (e ⟨j,b⟩)=
        (h:ℝ)*(V*(diagonal (fun k => v (f (.inl (idx k)))))*Vᵀ) i j+D (e ⟨i,a⟩) (e ⟨j,b⟩)) ∧
      (∀ x,D x x≤s+η) ∧ (∀ i a b,-η≤D (e ⟨i,a⟩) (e ⟨i,b⟩)) ∧
      (∀ i j,i≠j → ∀ a b,|D (e ⟨i,a⟩) (e ⟨j,b⟩)|≤η) := by
  let L := ((d+1:ℕ):ℝ)
  let c := (Real.sqrt L)⁻¹
  have Lp : 0<L := by dsimp [L]; positivity
  have nc : (n:ℝ)*c^2=(h:ℝ) := by
    have Lsq := Real.sq_sqrt Lp.le
    rw [size,Nat.cast_mul]
    change (h:ℝ)*L*(Real.sqrt L)⁻¹^2=_
    rw [inv_pow,Lsq,mul_assoc,mul_inv_cancel₀ Lp.ne',mul_one]
  obtain ⟨O,W,ho,hw,weights,means,rows,cross⟩ := orbit_of_group_matrices (fun _ : Fin h => d)
    P hP e f idx V hV
  let core (k : Fin h) := v (f (.inl k))
  let extra (k : Fin h) := if k∈matchedPositions idx then 0 else core k
  let T := orientation extra W
  let Q (i : Fin h) := orientation (Fin.cons 0 (fun j : Fin d => v (f (.inr ⟨i,j⟩)))) (P i)
  let S := V*diagonal (core ∘ idx)*Vᵀ
  have hext (i j : Fin h) : |T i j|≤B := inverse_coarse_entry_bound extra
    (fun k => by dsimp only [extra]; split <;> first | exact le_rfl | exact (hv _).le) B hB
    (fun k => by dsimp only [extra]; split <;> first | exact hB | apply hcoarse; assumption) W hw i j
  have skeleton : orientation core W=S+T := by
    have fix : W.submatrix id idx=V := by ext i j; exact weights i j
    simpa only [fix] using (physical_head_tail_split idx core (fun k => hv _) W hw).1
  let D : Square n := fun x y =>
    let i := e.symm x
    let j := e.symm y
    (h:ℝ)*T i.1 j.1+(if i.1=j.1 then (n:ℝ)*Q i.1 i.2 j.2 else 0)
  have entry (i j : Fin h) (a b : Fin (d+1)) :
      D (e ⟨i,a⟩) (e ⟨j,b⟩)=(h:ℝ)*T i j+(if i=j then (n:ℝ)*Q i a b else 0) := by simp [D]
  have cap (i j : Fin h) : |(h:ℝ)*T i j|≤(h:ℝ)*B := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hext i j) (Nat.cast_nonneg _)
  refine ⟨O,D,ho,?_,?_,?_,?_⟩
  · intro i j a b
    have formula := inverse_active_entries e f O W P c (fun i a j => by rw [means,mean]) rows cross v i j a b
    change orientation v O (e ⟨i,a⟩) (e ⟨j,b⟩)=c^2*orientation core W i j+(if i=j then Q i a b else 0) at formula
    rw [formula,skeleton,Matrix.add_apply,entry,mul_add,←mul_assoc,nc,mul_add,mul_ite,mul_zero]
    change _=(h:ℝ)*S i j+_
    ring
  · intro x
    obtain ⟨⟨i,a⟩,rfl⟩ := e.surjective x
    rw [entry,if_pos rfl]
    linarith only [(abs_le.mp (cap i i)).2,diag i a]
  · intro i a b
    rw [entry,if_pos rfl]
    linarith only [(abs_le.mp (cap i i)).1,lower i a b]
  · intro i j neq a b
    rw [entry,if_neg neq,add_zero]
    exact (cap i j).trans room

end
end VolumePaper.FixedEnd

