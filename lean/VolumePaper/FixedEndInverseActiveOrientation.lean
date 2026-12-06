import VolumePaper.FixedEndInverseProtector
import VolumePaper.FixedEndInverseActiveOrbit

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

private theorem labelled_protector {L a : ℕ} (size : L=2^a) (z : Fin L) (hz : z.val=0)
    (f : ℝ) (hf : 0<f) (h1 : f<1) (w : Fin L → ℝ) (hw : ∀ j,0≤w j)
    (w0 : w z=0) (A : ℝ) (cap : ∀ j,w j≤A)
    (hd : ∀ i j : Fin L,0< i.val → i≤j → w j≤w i) :
    ∃ P : Square L,Orthogonal P ∧ (∀ i,P i z=(Real.sqrt (L:ℝ))⁻¹) ∧
      (∀ i,(L:ℝ)*orientation w P i i=∑ j,w j) ∧
      ∀ i j,-(⌈(30/f)^4⌉₊:ℝ)*A-f*(∑ j,w j)≤(L:ℝ)*orientation w P i j := by
  subst L
  obtain rfl : z=⟨0,by positivity⟩ := Fin.ext hz
  simpa using inverse_dyadic_protector a f hf h1 w hw w0 A cap hd

/-- A single true prescribed-orbit orientation in the N active rows.
The scalar inputs are precisely the budget for the bin-mean covariance
and each cyclically apportioned contrast pile. Every physical entry is
controlled simultaneously, for arbitrary chosen head strengths. -/
theorem inverse_active_orientation {h d n r a : ℕ} (size : n=h*(d+1)) (dyadic : d+1=2^a)
    (e : (Σ _i : Fin h, Fin (d+1)) ≃ Fin n) (f : (Fin h ⊕ (Σ _i : Fin h,Fin d)) ≃ Fin n)
    (idx : Fin r ↪ Fin h) (V : RMat h r) (hV : Parseval V)
    (v : Fin n → ℝ) (hv : ∀ k,0<v k) (B s η A δ : ℝ) (hB : 0≤B) (hA : 0≤A)
    (hδ : 0<δ) (δ1 : δ<1)
    (hcoarse : ∀ i,i∉matchedPositions idx → v (f (.inl i))≤B) (room : (h:ℝ)*B≤η)
    (cap : ∀ i j,v (f (.inr ⟨i,j⟩))≤A)
    (ordered : ∀ i,Antitone (fun j : Fin d => v (f (.inr ⟨i,j⟩))))
    (diag : ∀ i,(h:ℝ)*B+(h:ℝ)*(∑ j : Fin d,v (f (.inr ⟨i,j⟩)))≤s+η)
    (low : ∀ i,(h:ℝ)*B+(h:ℝ)*((⌈(30/δ)^4⌉₊:ℝ)*A+δ*(∑ j : Fin d,v (f (.inr ⟨i,j⟩))))≤η) :
    ∃ (O D : Square n),Orthogonal O ∧
      (∀ i j x y,(n:ℝ)*orientation v O (e ⟨i,x⟩) (e ⟨j,y⟩)=
        (h:ℝ)*(V*(diagonal (fun k => v (f (.inl (idx k)))))*Vᵀ) i j+D (e ⟨i,x⟩) (e ⟨j,y⟩)) ∧
      (∀ x,D x x≤s+η) ∧ (∀ i x y,-η≤D (e ⟨i,x⟩) (e ⟨i,y⟩)) ∧
      (∀ i j,i≠j → ∀ x y,|D (e ⟨i,x⟩) (e ⟨j,y⟩)|≤η) := by
  let tail (i : Fin h) (j : Fin d) := v (f (.inr ⟨i,j⟩))
  let w (i : Fin h) : Fin (d+1) → ℝ := Fin.cons 0 (tail i)
  have pos i j : 0≤w i j := Fin.cases (by simp [w]) (fun k => by simpa [w,tail] using (hv (f (.inr ⟨i,k⟩))).le) j
  have bound i j : w i j≤A := Fin.cases (by simpa [w] using hA) (fun k => by simpa [w,tail] using cap i k) j
  have sort i (j k : Fin (d+1)) (p : 0<j.val) (order : j≤k) : w i k≤w i j := by
    obtain ⟨u,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show j≠0 by intro q; subst j; exact (Nat.lt_irrefl _ p))
    obtain ⟨t,rfl⟩ := Fin.exists_succ_eq_of_ne_zero (show k≠0 by intro q; subst k; exact (by simpa using order))
    simpa [w,tail] using ordered i (Fin.succ_le_succ_iff.mp order)
  choose P hP hm hd hl using fun i => labelled_protector dyadic (0 : Fin (d+1)) rfl δ hδ δ1
    (w i) (pos i) (by simp [w]) A (bound i) (sort i)
  have ns : (n:ℝ)=(h:ℝ)*((d+1:ℕ):ℝ) := by exact_mod_cast size
  apply inverse_active_orbit_of_contrasts size e f idx V hV v hv B s η hB hcoarse room P hP hm
  · intro i x
    have sumEq : ∑ j,w i j=∑ j,tail i j := by rw [Fin.sum_univ_succ]; simp [w]
    have H := hd i x
    rw [sumEq] at H
    rw [ns,mul_assoc]
    change (h:ℝ)*(((d+1:ℕ):ℝ)*orientation (w i) (P i) x x)≤_
    rw [H]
    linarith only [diag i]
  · intro i x y
    have sumEq : ∑ j,w i j=∑ j,tail i j := by rw [Fin.sum_univ_succ]; simp [w]
    have H := hl i x y
    rw [sumEq] at H
    rw [ns,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left H (Nat.cast_nonneg h))
    change -η+_≤_
    dsimp only [tail]
    linarith only [low i]

end
end VolumePaper.FixedEnd

