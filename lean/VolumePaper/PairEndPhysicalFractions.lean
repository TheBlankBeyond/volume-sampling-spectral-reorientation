import VolumePaper.PairEndCoverReal
import VolumePaper.PairEndConcentrationRigidity

namespace VolumePaper.PairEnd.Cover
open Filter
open scoped Topology

/-- Every strict positive-tail block witness admits positive fractions for
both physical blocks. In particular when the reserve has zero limiting
mass, the secondary group may still occupy a fixed positive fraction. -/
theorem positive_physical_fractions {a t s w r e₀ e d : ℝ} (ht : 0<t) (hd : 0<d)
    (hw : 0≤w) (h : BlockMerits a t s w r e₀ e d) :
    ∃ p q : ℝ,0<p ∧ 0<q ∧ p+q=1 ∧ d*w<q ∧
      3*e*p*(s+p*r)>3*e₀+2*s*p*r+p^2*r^2 ∧ e*(p*r+3*a)>4*a*r ∧
      3*e*d>1+d*r ∧
      3*e*(p*(1+d*r)+d*(3*a+p*r))>2*(3*a+p*r)*(1+d*r) ∧
      d*(w+q*r)≤q*(1+d*r) := by
  let P := 1-d*w
  obtain ⟨hp,hc,hs,hsec,hm⟩ := h
  let C (x : ℝ) := 3*e*x*(s+x*r)-(3*e₀+2*s*x*r+x^2*r^2)
  let S (x : ℝ) := e*(x*r+3*a)-4*a*r
  let M (x : ℝ) := 3*e*(x*(1+d*r)+d*(3*a+x*r))-2*(3*a+x*r)*(1+d*r)
  have cC : Continuous C := by dsimp [C]; fun_prop
  have cS : Continuous S := by dsimp [S]; fun_prop
  have cM : Continuous M := by dsimp [M]; fun_prop
  let v (j : ℕ) : ℝ := P-1/(j+1:ℝ)
  have hv : Tendsto v atTop (𝓝 P) := by
    simpa [v] using (tendsto_const_nhds (x:=P)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  have HH : ∀ᶠ j in atTop,0<v j ∧ 0<C (v j) ∧ 0<S (v j) ∧ 0<M (v j) := by
    exact (hv.eventually (lt_mem_nhds hp)).and (((cC.continuousAt.tendsto.comp hv).eventually
      (lt_mem_nhds (sub_pos.mpr (hc ht)))).and (((cS.continuousAt.tendsto.comp hv).eventually
      (lt_mem_nhds (sub_pos.mpr hs))).and ((cM.continuousAt.tendsto.comp hv).eventually
      (lt_mem_nhds (sub_pos.mpr hm)))))
  obtain ⟨j,pj,cj,sj,mj⟩ := HH.exists
  have hlt : v j<P := by dsimp [v]; linarith only [show 0<1/((j:ℝ)+1) by positivity]
  change v j<1-d*w at hlt
  have qj : d*w<1-v j := by linarith only [hlt]
  refine ⟨v j,1-v j,pj,(mul_nonneg hd.le hw).trans_lt qj,by ring,qj,
    sub_pos.mp cj,sub_pos.mp sj,hsec,sub_pos.mp mj,?_⟩
  linarith only [qj]

end VolumePaper.PairEnd.Cover
