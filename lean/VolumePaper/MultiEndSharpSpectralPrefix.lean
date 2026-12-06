import VolumePaper.MultiEndSharpInversePlacement
import VolumePaper.MultiEndLabels

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

/-- On an arbitrary positive decreasing spectrum, retain its t leading
tails at the actual quantile v_(k+t), cap all but l weak heads at L,
and isolate every other coordinate. This is a spectrum-only prefix
constraint with no frame or orientation hypothesis. -/
theorem sharp_spectral_prefix {k m t l h : ℕ} (ht : 1600≤t) (hp : 0<h)
    (size : 3*Real.sqrt t≤h) (tm : t≤m) (lk : l≤k) (lt : l≤t) (pop : 4*t≤t+(k-l))
    (v : Fin (k+m)→ℝ) (vp : ∀i,0<v i) (hs : Antitone v)
    {L : ℝ} (lp : 0<L) (strong : ∀i : Fin (k-l),L≤v ⟨i.val,by have := i.isLt; omega⟩) :
    let w := (v ⟨k+t-1,by omega⟩)⁻¹
    let a : ℝ := ((t+(k-l))/(4*t):ℕ)
    let D : ℝ := L⁻¹*((t+(k-l)+4*t-1)/(4*t):ℕ)
    let B := x v k/a
    (((9/10:ℝ)*t)/w)*(((t-l:ℕ):ℝ)-h-2*B*D)≤
      (7/2:ℝ)*B*((t:ℝ)-(t-l:ℕ)+h+2*B*D) := by
  let r := k-l
  let u := l+(m-t)
  have pair : r+l≤k := by dsimp [r]; omega
  let e₀ := inverseLabelEquiv pair tm
  have eq : 0+u=(k-r-l)+u := by dsimp [u,r]; omega
  let e := (Equiv.sumCongr (Equiv.refl (Fin (t+r))) (finCongr eq)).trans e₀
  let w := (v ⟨k+t-1,by omega⟩)⁻¹
  have tails (j : Fin t) : (v (e (.inl (j.castAdd r))))⁻¹≤w := by
    apply inv_anti₀ (vp _)
    apply hs
    change (e (.inl (j.castAdd r))).val≤k+t-1
    simp [e,e₀,inverseLabelEquiv,inverseLabel,j.isLt]
    have := j.isLt
    omega
  have heads (j : Fin r) : (v (e (.inl (j.natAdd t))))⁻¹≤L⁻¹ := by
    apply inv_anti₀ lp
    convert strong j using 2
    apply Fin.ext
    simp [e,e₀,inverseLabelEquiv,inverseLabel,Fin.val_natAdd]
  exact sharp_inverse_prefix_placement (u:=u) ht hp size (Nat.le_add_right _ _)
    (by dsimp [r,u]; omega) lt (by dsimp [u]; omega) pop e v vp (inv_pos.mpr (vp _))
    (inv_pos.mpr lp) tails heads

#print axioms sharp_spectral_prefix
end VolumePaper.MultiEnd
