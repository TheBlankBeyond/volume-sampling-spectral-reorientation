import VolumePaper.FixedEndInverseActiveSelection
import VolumePaper.FixedEndInverseActiveOrientation

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

/-- The protected active-orbit root for the inverse lower bound. It consumes
an actual positive, sorted-within-bin spectrum. The single orthogonal
orientation it returns protects all omission sets of size at most k,
with all missing labels charged as reserve observations.
-/
theorem inverse_active_uniform_protection {h d n r a k : ℕ}
    (hr : 0<r) (size : n=h*(d+1)) (dyadic : d+1=2^a) (bins : (r+1).choose 2+1<h)
    (e : (Σ _i : Fin h,Fin (d+1)) ≃ Fin n) (f : (Fin h ⊕ (Σ _i : Fin h,Fin d)) ≃ Fin n)
    (idx : Fin r ↪ Fin h) (v : Fin n → ℝ) (hv : ∀ j,0<v j)
    (B s η A δ : ℝ) (hB : 0≤B) (hs : 0<s) (hη : 0≤η) (hA : 0≤A) (hδ : 0<δ) (δ1 : δ<1)
    (hcoarse : ∀ i,i∉matchedPositions idx → v (f (.inl i))≤B) (room : (h:ℝ)*B≤η)
    (cap : ∀ i j,v (f (.inr ⟨i,j⟩))≤A)
    (ordered : ∀ i,Antitone (fun j : Fin d => v (f (.inr ⟨i,j⟩))))
    (diag : ∀ i,(h:ℝ)*B+(h:ℝ)*(∑ j : Fin d,v (f (.inr ⟨i,j⟩)))≤s+η)
    (low : ∀ i,(h:ℝ)*B+(h:ℝ)*((⌈(30/δ)^4⌉₊:ℝ)*A+δ*(∑ j : Fin d,v (f (.inr ⟨i,j⟩))))≤η)
    (C : ℝ) (hc : C< inverseGame k s (diagonal (fun j => Real.sqrt (v (f (.inl (idx j))))))) :
    ∃ O : Square n,Orthogonal O ∧ ∀ J : Finset (Fin n),J.card≤k →
      C-(((r+1).choose 2+1:ℕ):ℝ)/h*((r:ℝ)/s)-(k:ℝ)^2*η/s^2≤
        (principal (orientation v O) J)⁻¹.trace/(n:ℝ)+((k-J.card:ℕ):ℝ)/s := by
  let w (j : Fin r) := v (f (.inl (idx j)))
  let P := diagonal (fun j => Real.sqrt (w j))
  obtain ⟨V,hV,good⟩ := inverse_template_on_bins hr bins s hs P C hc
  obtain ⟨O,D,ho,entries,di,lo,cross⟩ := inverse_active_orientation size dyadic e f idx V hV
    v hv B s η A δ hB hA hδ δ1 hcoarse room cap ordered diag low
  have hp : 0<h := by omega
  have np : 0<n := by rw [size]; exact Nat.mul_pos hp (Nat.succ_pos _)
  exact ⟨O,ho,inverse_active_selected_cost np hp e V w (fun j => (hv _).le) (orientation v O) D
    (orientation_posDef v hv O ho) s η _ hs hη entries di lo cross (fun f => (good f).le)⟩

end
end VolumePaper.FixedEnd

