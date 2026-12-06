import VolumePaper.FixedEndLargeTail

namespace VolumePaper.FixedEnd
open scoped BigOperators
noncomputable section

/-- A single rational smoothing parameter and uniform cap for every
far-tail branch of the recursive finite-rank comparison. -/
theorem direct_band_controls (K d M B S : ℝ) (k1 : 1≤K) (d1 : 1≤d) (m1 : 1≤M)
    (room : K*d*M^3≤B) (hs : M⁻¹≤S) :
    let θ := M⁻¹
    ∃ (δ p : ℝ),0<δ ∧ 0<p ∧ d*p≤θ ∧ d*δ≤θ ∧ K*δ/p≤θ ∧ K*δ≤θ ∧
      ∀ a : ℝ,B*a≤1 → a/S≤δ := by
  have kp : 0<K := by linarith
  have dp : 0<d := by linarith
  have mp : 0<M := by linarith
  let θ := M⁻¹
  have tp : 0<θ := inv_pos.mpr mp
  have tle : θ≤1 := inv_le_one_of_one_le₀ m1
  let δ := θ^2/(K*d)
  let p := θ/d
  have de : 0<δ := by dsimp [δ]; positivity
  have pp : 0<p := div_pos tp dp
  have e1 : d*p=θ := by dsimp [p]; field_simp
  have e2 : K*δ/p=θ := by dsimp [p,δ]; field_simp
  have e3 : d*δ=θ*(θ/K) := by dsimp [δ]; field_simp
  have e4 : K*δ=θ*(θ/d) := by dsimp [δ]; field_simp
  have nearK := (div_le_one kp).mpr (tle.trans k1)
  have nearD := (div_le_one dp).mpr (tle.trans d1)
  refine ⟨δ,p,de,pp,e1.le,e3.le.trans (mul_le_of_le_one_right tp.le nearK),e2.le,
    e4.le.trans (mul_le_of_le_one_right tp.le nearD),?_⟩
  intro a ha
  apply (div_le_iff₀ (tp.trans_le hs)).mpr
  apply le_of_mul_le_mul_left _ ((show 0<K*d*M^3 by positivity).trans_le room)
  have e : K*d*M^3*(δ*θ)=1 := by dsimp [δ,θ]; field_simp
  have b := mul_le_mul room (mul_le_mul_of_nonneg_left hs de.le) (mul_nonneg de.le tp.le)
    ((show 0<K*d*M^3 by positivity).le.trans room)
  exact ha.trans (e ▸ b)

end
end VolumePaper.FixedEnd
