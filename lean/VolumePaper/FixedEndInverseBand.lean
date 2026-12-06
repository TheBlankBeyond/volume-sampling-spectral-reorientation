import VolumePaper.FixedEndBands
import VolumePaper.PairEndConcentrationRigidity

namespace VolumePaper.FixedEnd
open Finset VolumePaper.Model
noncomputable section

/-- A prescribed increasing schedule of rank cutoffs contains a band of
small mass. The schedule itself is independent of the physical spectrum. -/
theorem affordable_inverse_band {n : ℕ} (w : Fin n→ℝ) (hw : ∀ i,0≤w i)
    (ord : Antitone w) {m M : ℕ} (hM : 0<M)
    (p : ℕ→ℕ) (p0 : m≤p 0) (ip : StrictMono p) (cap : p (M+1)≤n)
    (norm : massAfter w m=1) :
    ∃ i : Fin (M+1),p (i.val+1)≤n ∧
      massAfter w (p i.val)-massAfter w (p (i.val+1))≤(M:ℝ)⁻¹ ∧
      ∀ j : Fin n,p (i.val+1)≤j.val → ((p (i.val+1)-m:ℕ):ℝ)*w j≤1 := by
  let S j := massAfter w (p j)
  have base : S 0≤1 := by
    rw [←norm]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [mem_filter,mem_univ,true_and] at hi ⊢
      exact p0.trans hi
    · intro i _ _
      exact hw i
  have small : ∃ i : Fin (M+1),S i.val-S (i.val+1)≤(M:ℝ)⁻¹ := by
    by_contra! H
    have decay j : j≤M+1 → S j≤1-(j:ℝ)*(M:ℝ)⁻¹ := by
      induction j with
      | zero => intro _; simpa using base
      | succ j ih =>
        intro hj
        have a := ih (by omega)
        have b := H ⟨j,by omega⟩
        change (M:ℝ)⁻¹<S j-S (j+1) at b
        push_cast
        linarith only [a,b]
    have mp : 0<(M:ℝ) := by exact_mod_cast hM
    have z : 0≤S (M+1) := sum_nonneg (fun i _ => hw i)
    have h := decay (M+1) le_rfl
    push_cast at h
    nlinarith only [h,z,mul_inv_cancel₀ mp.ne',inv_pos.mpr mp]
  obtain ⟨i,hi⟩ := small
  let b := p (i.val+1)
  have bm : m≤b := p0.trans (ip.monotone (Nat.zero_le _))
  have bn : b≤n := (ip.monotone (by have := i.isLt; omega)).trans cap
  refine ⟨i,bn,hi,fun j hj => ?_⟩
  have eq := split_mass_after w bm bn
  have lower : (∑ _i : Fin (b-m),w j)≤∑ i : Fin (b-m),w ⟨m+i.val,by have := i.isLt; omega⟩ := by
    exact sum_le_sum (fun i _ => ord (show m+i.val≤j.val by have := i.isLt; omega))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at lower
  linarith only [lower,eq,norm,show 0≤massAfter w b from sum_nonneg (fun i _ => hw i)]

/-- The sum of the smallest suffix of an ordered spectrum is at most
its size times the average of any containing suffix. -/
theorem reserve_suffix_average {n b a : ℕ} (ba : b≤a) (an : a≤n)
    (w : Fin n→ℝ) (ord : Antitone w) :
    ((n-b:ℕ):ℝ)*massAfter w a≤((n-a:ℕ):ℝ)*massAfter w b := by
  classical
  let L := univ.filter (fun i : Fin n => b ≤ i.val ∧ i.val < a)
  let R := univ.filter (fun i : Fin n => a ≤ i.val)
  have l : L.card=a-b := by
    let f : Fin (a-b) → Fin n := fun i => ⟨b+i.val,by have := i.isLt; omega⟩
    have inj : Function.Injective f := by
      intro i j h
      apply Fin.ext
      have e := congrArg Fin.val h
      change b+i.val=b+j.val at e
      omega
    have eq : L=univ.map ⟨f,inj⟩ := by
      ext i
      constructor
      · intro hi
        simp only [L,mem_filter,mem_univ,true_and] at hi
        exact mem_map.mpr ⟨⟨i.val-b,by omega⟩,mem_univ _,Fin.ext (by dsimp [f]; omega)⟩
      · intro hi
        obtain ⟨j,_,rfl⟩ := mem_map.mp hi
        simp only [L,mem_filter,mem_univ,true_and,f]
        change b≤b+j.val ∧ b+j.val<a
        have := j.isLt
        omega
    simp [eq]
  have r : R.card=n-a := by
    have eq : R=(matchedPositions (Fin.castLEEmb an))ᶜ := by
      ext i
      simp [R,mem_initial_heads,not_lt]
    rw [eq,card_compl,Fintype.card_fin]
    simp [matchedPositions]
  have dlr : Disjoint L R := by
    apply disjoint_left.mpr
    intro i hi hj
    simp only [L,R,mem_filter,mem_univ,true_and] at hi hj
    omega
  have union : L∪R=univ.filter (fun i : Fin n => b ≤ i.val) := by
    ext i
    simp only [L,R,mem_union,mem_filter,mem_univ,true_and]
    omega
  have split : (∑ i∈L,w i)+(∑ j∈R,w j)=massAfter w b := by
    rw [massAfter,←union,sum_union dlr]
  have h : ∑ i∈L,∑ j∈R,w j≤∑ i∈L,∑ j∈R,w i := by
    exact sum_le_sum fun i hi => sum_le_sum fun j hj => ord (by
      simp only [L,R,mem_filter,mem_univ,true_and] at hi hj
      change i.val≤j.val
      omega)
  simp only [sum_const,nsmul_eq_mul,l,r,←mul_sum] at h
  change ((n-b:ℕ):ℝ)*(∑ j∈R,w j)≤_
  rw [←split,show n-b=(a-b)+(n-a) by omega]
  push_cast
  nlinarith only [h]

#print axioms affordable_inverse_band
#print axioms reserve_suffix_average

end
end VolumePaper.FixedEnd
