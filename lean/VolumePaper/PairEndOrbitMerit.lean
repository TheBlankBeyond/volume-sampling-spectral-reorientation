import VolumePaper.PairEndAtoms

namespace VolumePaper.PairEnd
open Finset

/-- A positive skew in the first two diagonals and the strict complementary
minor order improve the equal-diagonal value. The new proportions equalize
the costs of all three row pairs simultaneously. -/
theorem tilted_triangle_merit {k m n N : ℝ} (hk : 0<k) (hsmall : k<1/3)
    (hm : 0<m) (hn : 0<n) (hN : 0<N) (hgap : n<N) (hmn : m≤n+N)
    (tri :
      let d := 1/3+k
      let f := 1/3-k
      let g := (1/3:ℝ)
      let U := m/(d*f)
      let V := n/(d*g)
      let W := N/(f*g)
      W<U+V ∧ V<U+W ∧ U<V+W) :
    let d := 1/3+k
    let f := 1/3-k
    let g := (1/3:ℝ)
    let E := m+n+N
    ∃ p q r : ℝ, 0<p ∧ 0<q ∧ 0<r ∧ p+q+r=1 ∧
      2/3<E*(p*f+q*d)/m ∧ 2/3<E*(p*g+r*d)/n ∧ 2/3<E*(q*g+r*f)/N := by
  let g := (1/3:ℝ)
  let d := g+k
  let f := g-k
  let U := m/(d*f)
  let V := n/(d*g)
  let W := N/(f*g)
  let X := (U+V-W)/2
  let Y := (U+W-V)/2
  let Z := (V+W-U)/2
  let H := d*X+f*Y+g*Z
  let E := m+n+N
  have gd : 0<g := by norm_num [g]
  have dd : 0<d := add_pos gd hk
  have fd : 0<f := sub_pos.mpr hsmall
  change W<U+V ∧ V<U+W ∧ U<V+W at tri
  have px : 0<X := by dsimp only [X]; linarith only [tri.1]
  have py : 0<Y := by dsimp only [Y]; linarith only [tri.2.1]
  have pz : 0<Z := by dsimp only [Z]; linarith only [tri.2.2]
  have pH : 0<H := by dsimp only [H]; positivity
  have txy : X+Y=U := by dsimp [X,Y]; ring
  have txz : X+Z=V := by dsimp [X,Z]; ring
  have tyz : Y+Z=W := by dsimp [Y,Z]; ring
  have id : (2*g*d*f)*(H-E/(2*g))=k*(g*(n-N)+k*(m-n-N)) := by
    dsimp only [H,X,Y,Z,U,V,W,E]
    field_simp [gd.ne',dd.ne',fd.ne']
    dsimp only [d,f]
    ring
  have neg : k*(g*(n-N)+k*(m-n-N))<0 := by
    have h₁ := mul_neg_of_pos_of_neg gd (sub_neg.mpr hgap)
    have h₂ := mul_nonpos_of_nonneg_of_nonpos hk.le (show m-n-N≤0 by linarith only [hmn])
    exact mul_neg_of_pos_of_neg hk (by linarith only [h₁,h₂])
  have hH : H<E/(2*g) := by
    by_contra! hh
    exact (not_lt_of_ge (mul_nonneg (show 0≤2*g*d*f by positivity) (sub_nonneg.mpr hh)))
      (id.trans_lt neg)
  have hval : 2/3<E/H := by
    apply (lt_div_iff₀ pH).2
    norm_num [g] at hH
    linarith only [hH]
  refine ⟨d*X/H,f*Y/H,g*Z/H,by positivity,by positivity,by positivity,?_,?_,?_,?_⟩
  · rw [←add_div,←add_div]; exact div_self pH.ne'
  · have Hxy : d*X/H*f+f*Y/H*d=m/H := by
      rw [show d*X/H*f+f*Y/H*d=(X+Y)*(d*f)/H by ring,txy]
      dsimp only [U]; rw [div_mul_cancel₀ _ (mul_ne_zero dd.ne' fd.ne')]
    change 2/3<E*(d*X/H*f+f*Y/H*d)/m
    rw [Hxy,show E*(m/H)/m=E/H by field_simp [hm.ne',pH.ne']]
    exact hval
  · have Hxz : d*X/H*g+g*Z/H*d=n/H := by
      rw [show d*X/H*g+g*Z/H*d=(X+Z)*(d*g)/H by ring,txz]
      dsimp only [V]; rw [div_mul_cancel₀ _ (mul_ne_zero dd.ne' gd.ne')]
    change 2/3<E*(d*X/H*g+g*Z/H*d)/n
    rw [Hxz,show E*(n/H)/n=E/H by field_simp [hn.ne',pH.ne']]
    exact hval
  · have Hyz : f*Y/H*g+g*Z/H*f=N/H := by
      rw [show f*Y/H*g+g*Z/H*f=(Y+Z)*(f*g)/H by ring,tyz]
      dsimp only [W]; rw [div_mul_cancel₀ _ (mul_ne_zero fd.ne' gd.ne')]
    change 2/3<E*(f*Y/H*g+g*Z/H*f)/N
    rw [Hyz,show E*(N/H)/N=E/H by field_simp [hN.ne',pH.ne']]
    exact hval

end VolumePaper.PairEnd

