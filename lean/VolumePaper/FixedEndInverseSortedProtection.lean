import VolumePaper.FixedEndInverseActiveProtection
import VolumePaper.FixedEndInverseActiveSpectrum

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- Sorted-spectrum version of the complete active construction. Only its
head, remaining mass and maximum, and scalar dimension budgets are inputs.
The orientation realizes the given entire active spectrum. -/
theorem inverse_sorted_active_protection {h d n r a k : ℕ}
    (hr : 0<r) (rh : r≤h) (rn : r≤n) (size : n=h*(d+1)) (dyadic : d+1=2^a)
    (bins : (r+1).choose 2+1<h) (v : Fin n → ℝ) (hv : ∀ j,0<v j) (ord : Antitone v)
    (S A s η δ : ℝ) (mass : massAfter v r≤S) (small : ∀ j,r≤j.val → v j≤A)
    (hS : 0≤S) (hA : 0≤A) (hs : 0<s) (hη : 0≤η) (hδ : 0<δ) (δ1 : δ<1)
    (room : (h:ℝ)*(S/((d*h:ℕ)+1:ℝ))≤η)
    (diag : (h:ℝ)*(S/((d*h:ℕ)+1:ℝ))+(S+(h:ℝ)*A)≤s+η)
    (low : (h:ℝ)*(S/((d*h:ℕ)+1:ℝ))+(h:ℝ)*(⌈(30/δ)^4⌉₊:ℝ)*A+δ*(S+(h:ℝ)*A)≤η)
    (C : ℝ) (hc : C< inverseGame k s (diagonal (fun j : Fin r => Real.sqrt (v (Fin.castLEEmb rn j))))) :
    ∃ O : Square n,Orthogonal O ∧ ∀ J : Finset (Fin n),J.card≤k →
      C-(((r+1).choose 2+1:ℕ):ℝ)/h*((r:ℝ)/s)-(k:ℝ)^2*η/s^2≤
      (principal (orientation v O) J)⁻¹.trace/(n:ℝ)+((k-J.card:ℕ):ℝ)/s := by
  let B := S/((d*h:ℕ)+1:ℝ)
  let idx := Fin.castLEEmb rh
  have hh : 0<h := hr.trans_le rh
  obtain ⟨f,heads,coarse,cap,ordered,loads⟩ := inverse_active_sorted_axes rh hh size v
    (fun j => (hv j).le) ord A S hA mass small
  let e : (Σ _i : Fin h,Fin (d+1)) ≃ Fin n := Fintype.equivFinOfCardEq (by simp [size])
  have head (j : Fin r) : f (.inl (idx j))=Fin.castLEEmb rn j := Fin.ext (heads j)
  have pp : 0≤B := by dsimp [B]; positivity
  apply inverse_active_uniform_protection hr size dyadic bins e f idx v hv B s η A δ pp hs hη hA hδ δ1 coarse room cap ordered
  · intro i
    exact (add_le_add_right (loads i) ((h:ℝ)*B)).trans diag
  · intro i
    have L := mul_le_mul_of_nonneg_left (loads i) hδ.le
    change (h:ℝ)*B+_≤_
    dsimp only [B] at *
    linarith only [low,show (h:ℝ)*((⌈(30/δ)^4⌉₊:ℝ)*A+δ*(∑ j,v (f (.inr ⟨i,j⟩))))=
      (h:ℝ)*(⌈(30/δ)^4⌉₊:ℝ)*A+δ*((h:ℝ)*(∑ j,v (f (.inr ⟨i,j⟩)))) by ring,L]
  · simpa only [head] using hc

end
end VolumePaper.FixedEnd

