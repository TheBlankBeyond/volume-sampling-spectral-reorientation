import VolumePaper.MultiEndGaussianReservePrefix
import VolumePaper.MultiEndLabels

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

/-- On an arbitrary positive decreasing spectrum, retain its t leading
tails at the actual quantile v_(k+t), cap all but l weak heads at L,
and protect the intermediate reserve harmonically. This is a spectrum-only prefix
constraint with no frame or orientation hypothesis. -/
theorem gaussian_reserved_spectral_prefix {k m t r l h : ℕ} (ht : 4≤t) (hp : 0<h)
    (size : 3*Real.sqrt t≤h) (tm : t≤m) (pair : r+l≤k) (lt : l≤t) (pop : 4*t≤t+r)
    (v : Fin (k+m)→ℝ) (vp : ∀i,0<v i) (hs : Antitone v)
    {L d : ℝ} (lp : 0<L) (dp : 0<d) (strong : ∀i : Fin r,L≤v ⟨i.val,by have := i.isLt; omega⟩)
    (reserve : d*(∑i : Fin (k-r-l),(v ⟨r+i.val,by have := i.isLt; omega⟩)⁻¹)≤(k-r-l:ℕ)) :
    let w := (v ⟨k+t-1,by omega⟩)⁻¹
    let a : ℝ := ((t+r)/(4*t):ℕ)
    let D : ℝ := L⁻¹*((t+r+4*t-1)/(4*t):ℕ)
    let B := x v k/a
    (((t:ℝ)/128)/w)*(((t-l:ℕ):ℝ)-x v k/d-h-2*B*D)≤
      (7/2:ℝ)*B*((t:ℝ)-(t-l:ℕ)+x v k/d+h+2*B*D) := by
  let u := l+(m-t)
  let e := inverseLabelEquiv pair tm
  let w := (v ⟨k+t-1,by omega⟩)⁻¹
  have tails (j : Fin t) : (v (e (.inl (j.castAdd r))))⁻¹≤w := by
    apply inv_anti₀ (vp _)
    apply hs
    change (e (.inl (j.castAdd r))).val≤k+t-1
    simp [e,inverseLabelEquiv,inverseLabel,j.isLt]
    have := j.isLt
    omega
  have heads (j : Fin r) : (v (e (.inl (j.natAdd t))))⁻¹≤L⁻¹ := by
    apply inv_anti₀ lp
    convert strong j using 2
    apply Fin.ext
    simp [e,inverseLabelEquiv,inverseLabel,Fin.val_natAdd]
  have re (i : Fin (k-r-l)) : e (.inr (i.castAdd u))=⟨r+i.val,by have := i.isLt; omega⟩ := by
    apply Fin.ext
    simp [e,inverseLabelEquiv,inverseLabel,i.isLt]
  apply gaussian_reserved_prefix_placement (u:=u) ht hp size (Nat.le_add_right _ _)
    lt (by dsimp [u]; omega) pop e v vp (inv_pos.mpr (vp _)) (inv_pos.mpr lp) dp _ tails heads
  simpa only [re] using reserve

#print axioms gaussian_reserved_spectral_prefix
end VolumePaper.MultiEnd
