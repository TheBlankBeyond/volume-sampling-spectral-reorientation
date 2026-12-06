import VolumePaper.PairEndPhysicalFractions

namespace VolumePaper.PairEnd.Cover

structure PhysicalMerit (T a u V s e₀ : ℝ) : Prop where
  cross : T*(e₀+2*u*s+3*u^2)<2*(s+3*u)
  same : 2*T*a*u<a+u
  secondary : T*V<2
  mixed : T*(a+u)*V<a+u+V

theorem block_witness_strict {a t s w r e₀ e d : ℝ} (ha : 0<a) (ht : 0<t)
    (hd : 0<d) (hw : 0≤w) (hr : 0≤r) (he : 0<e) (hb : BlockMerits a t s w r e₀ e d) :
    ∃ p q : ℝ,0<p ∧ 0<q ∧ p+q=1 ∧
      PhysicalMerit (2/(e*p)) a (p*r/3) (p/3*((w+q*r)/q)) s e₀ := by
  obtain ⟨p,q,hp,hq,hs,_,hC,hD,hS,hM,hq'⟩ := positive_physical_fractions ht hd hw hb
  let T := 2/(e*p)
  let u := p*r/3
  let V := p/3*((w+q*r)/q)
  let V₀ := p/3*((1+d*r)/d)
  have hA : 0<a+u := by dsimp [u]; positivity
  have hV : 0≤V := by dsimp [V]; positivity
  have Vle : V≤V₀ := by
    apply mul_le_mul_of_nonneg_left _ (show 0≤p/3 by positivity)
    apply (div_le_div_iff₀ hq hd).2
    linarith only [hq']
  have hT : 0≤T := by dsimp [T]; positivity
  have hS' : T*V₀<2 := by
    dsimp [T,V₀]
    field_simp
    linarith only [hS]
  have hM' : T*(a+u)*V₀<a+u+V₀ := by
    dsimp [T,u,V₀]
    field_simp
    linarith only [hM]
  refine ⟨p,q,hp,hq,hs,?_,?_,?_,?_⟩
  · dsimp
    field_simp
    linarith only [hC]
  · dsimp
    field_simp
    linarith only [hD]
  · exact (mul_le_mul_of_nonneg_left Vle hT).trans_lt hS'
  · change T*(a+u)*V<a+u+V
    by_cases h : 1≤T*(a+u)
    · nlinarith only [mul_nonneg (sub_nonneg.mpr Vle) (sub_nonneg.mpr h),hM']
    · nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hV,hA]

end VolumePaper.PairEnd.Cover
