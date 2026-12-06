import VolumePaper.PairEndDirectPointLayout

namespace VolumePaper.PairEnd.DirectCover
open Finset VolumePaper.PairEnd VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- Every pointwise lower merit used by the compact forest on an arbitrary
original normalized ordered spectrum of dimension at least four. -/
theorem normalized_spectrum_lower_merits {m : ℕ} (v : Fin (2+(m+2)) → ℝ)
    (vp : ∀i,0<v i) (order : Antitone v) (mass : (∑j,spectralTail v j)=1) :
    PhysicalLowerMerits (spectralPoint v) (x v 2) (elementary (spectralTail v) 2) := by
  let t := spectralTail v
  let a := v ((0 : Fin 2).castAdd (m+2))
  let b := v ((1 : Fin 2).castAdd (m+2))
  let A := t 0
  let J := t 1
  have ap : 0<a := vp _
  have bp : 0<b := vp _
  have Ap : 0<A := vp _
  have Jp : 0<J := vp _
  have ab : A≤b := order (by change 1≤2+0;decide)
  have JA : J≤A := order (by change 2+0≤2+1;decide)
  have hj (j : Fin (m+1)) : v (j.succ.natAdd 2)≤J := order (by change 2+1≤2+(j.val+1);omega)
  obtain ⟨pre,del⟩ := spectral_prefix_deletion v vp order mass
  refine ⟨pre,?_,del,spectral_tilt v vp order mass,?_⟩
  · have H := physical_soules_merit v vp order mass
    change 1+(a-A)/(2*a+1)+a/(a+1+b)*(b-A)*(1-2*b*(1+2*b)/((1+2*b)^2-A^2))≤x v 2 at H
    apply le_trans _ H
    apply le_of_eq
    change 1+(b-b/a*A)/(2*b+b/a)+(b-A)*((1+2*b-A^2)/((1+2*b)^2-A^2))*(1/(1+b/a*(1+1/b)))=_
    have first : (b-b/a*A)/(2*b+b/a)=(a-A)/(2*a+1) := by field_simp
    have det : 0<(1+2*b)^2-A^2 := by nlinarith only [mul_pos (by linarith : 0<1+2*b-A) (by positivity : 0<1+2*b+A)]
    have rat : (1+2*b-A^2)/((1+2*b)^2-A^2)=1-2*b*(1+2*b)/((1+2*b)^2-A^2) := by field_simp;ring
    have f : 1/(1+b/a*(1+1/b))=a/(a+1+b) := by field_simp; ring
    rw [first,rat,f];ring
  · intro g gp gu
    obtain ⟨Y,z,sy,cy,zl,zu,cube,sym,det⟩ := physical_compact_group_merits v vp order mass J g Jp.le hj JA gp gu
    have rm := tail_remainder t mass
    refine ⟨Y,z,sy,cy,zl,zu,cube,?_,?_⟩
    · change min (b+(1-A-J)) _≤x v 2
      rw [←rm]
      exact sym
    · intro guard
      have g' : 1+z≤a+b-2*A := by
        change 1+z≤b/(b/a)+b-2*A at guard
        rwa [show b/(b/a)=a by field_simp] at guard
      change min (b+(1-A-J)) _≤x v 2
      rw [←rm]
      exact det g'

end
end VolumePaper.PairEnd.DirectCover
