import VolumePaper.MultiEndWishartMeshLimit
import VolumePaper.MultiEndWishartAsymptoticProfile

namespace VolumePaper.MultiEnd
open Finset Filter Real
open scoped BigOperators Topology

noncomputable def fullBandLimit (θ α β g : ℝ) :=
  -(θ*(β-α))*((2/g)/(1-α))+(β-α)*(2*θ^2/((1-β)^3*g^4))

theorem band_truncation_limit {θ α β g : ℝ} (gp : 0<g) :
    Tendsto (fun K : ℝ=>truncatedBandLimit θ K α β g) atTop (𝓝 (fullBandLimit θ α β g)) := by
  have grow : Tendsto (fun x : ℝ=>g*x) atTop atTop := (tendsto_const_mul_atTop_of_pos gp).mpr tendsto_id
  have decay : Tendsto (fun K : ℝ=>exp (-(g*K))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)
  have lin : Tendsto (fun K : ℝ=>(g*K)*exp (-(g*K))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp grow
  have weight : Tendsto (fun K : ℝ=>(2+g*K)*exp (-(g*K))) atTop (𝓝 0) := by
    simpa [add_mul] using ((tendsto_const_nhds (x:=(2:ℝ))).mul decay).add lin
  have ct (c : ℝ) : Tendsto (fun _ : ℝ=>c) atTop (𝓝 c) := tendsto_const_nhds
  simpa [truncatedBandLimit,fullBandLimit] using
    ((ct (-(θ*(β-α)))).mul ((((ct 2).sub weight).div_const g).div_const (1-α))).add
      (ct ((β-α)*(2*θ^2/((1-β)^3*g^4))))

theorem cubic_full_band_bound {x e l R θ : ℝ} (xp : 0<x) (ep : 0<e) (lp : 0<l)
    (rp : 0<R) (ratio : x+e≤R*x) (tn : 0≤θ) :
    fullBandLimit θ (1-(x+e)^3) (1-x^3) (l/x^2)≤
      (3*x*e)*(-(2*θ/(l*R^3))+2*R^2*θ^2/l^4) := by
  have h := cubic_mesh_estimates xp ep lp rp ratio
  have sq : 0≤θ^2 := sq_nonneg _
  have low := mul_le_mul_of_nonneg_left h.1 tn
  have high := mul_le_mul_of_nonneg_left h.2 sq
  unfold fullBandLimit
  rw [show (1-x^3)-(1-(x+e)^3)=(x+e)^3-x^3 by ring,
    show 1-(1-(x+e)^3)=(x+e)^3 by ring,show 1-(1-x^3)=x^3 by ring]
  calc
    _ = -(θ*(2*((x+e)^3-x^3)/((x+e)^3*(l/x^2))))+
        θ^2*(2*((x+e)^3-x^3)/((x^3)^3*(l/x^2)^4)) := by field_simp <;> ring
    _ ≤ -(θ*(2*(3*x*e)/(l*R^3)))+θ^2*(2*R^2*(3*x*e)/l^4) :=
      add_le_add (neg_le_neg low) high
    _ = _ := by ring

noncomputable def cubePos (J i : ℕ) : ℝ := (i:ℝ)/(J^2:ℕ)
noncomputable def cubeStep (J : ℕ) : ℝ := 1/(J^2:ℕ)
noncomputable def cubeStart (J i : ℕ) : ℝ := 1-(cubePos J i+cubeStep J)^3
noncomputable def cubeEnd (J i : ℕ) : ℝ := 1-(cubePos J i)^3
noncomputable def cubeRate (l : ℝ) (J i : ℕ) : ℝ := l/(cubePos J i)^2

theorem cube_band_facts {J i : ℕ} (jp : 0<J) (mem : i∈Ico J (J^2)) :
    0<cubePos J i ∧ 0<cubeStep J ∧ cubePos J i+cubeStep J≤(1+1/(J:ℝ))*cubePos J i ∧
      0≤cubeStart J i ∧ cubeStart J i<cubeEnd J i ∧ cubeEnd J i<1 := by
  obtain ⟨lo,hi⟩ := mem_Ico.mp mem
  have ip : 0<(i:ℝ) := by exact_mod_cast (by omega : 0 < i)
  have jpos : 0<(J:ℝ) := by exact_mod_cast jp
  have M : 0<((J^2:ℕ):ℝ) := by positivity
  have x : 0<cubePos J i := div_pos ip M
  have e : 0<cubeStep J := one_div_pos.mpr M
  have s : cubePos J i+cubeStep J≤1 := by
    rw [cubePos,cubeStep,←add_div,div_le_one M]
    exact_mod_cast hi
  have ratio : cubePos J i+cubeStep J≤(1+1/(J:ℝ))*cubePos J i := by
    dsimp only [cubePos,cubeStep]
    have h : (J:ℝ) ≤ i := by exact_mod_cast lo
    field_simp
    nlinarith only [h]
  refine ⟨x,e,ratio,sub_nonneg.mpr ?_,?_,sub_lt_self _ (pow_pos x 3)⟩
  · simpa using pow_le_pow_left₀ (by positivity : 0≤cubePos J i+cubeStep J) s 3
  · apply sub_lt_sub_left
    exact pow_lt_pow_left₀ (lt_add_of_pos_right _ e) x.le (by decide)

theorem cube_disjoint {J : ℕ} (jp : 0<J) {i j : ℕ} (ne : i≠j) :
    cubeEnd J i≤cubeStart J j ∨ cubeEnd J j≤cubeStart J i := by
  have M : 0<((J^2:ℕ):ℝ) := by positivity
  have ordered (s t : ℕ) (less : s<t) : cubeEnd J t≤cubeStart J s := by
    have pos : 0≤cubePos J s+cubeStep J := by dsimp [cubePos,cubeStep]; positivity
    have le : cubePos J s+cubeStep J≤cubePos J t := by
      rw [cubePos,cubeStep,cubePos,←add_div,div_le_div_iff_of_pos_right M]
      exact_mod_cast less
    exact sub_le_sub_left (pow_le_pow_left₀ pos le 3) _
  rcases lt_or_gt_of_ne ne with f|f
  · exact Or.inr (ordered _ _ f)
  · exact Or.inl (ordered _ _ f)

theorem cubic_mesh_band_bound {J : ℕ} (jp : 0<J) {l θ : ℝ} (lp : 0<l) (tn : 0≤θ) :
    (∑i∈Ico J (J^2),fullBandLimit θ (cubeStart J i) (cubeEnd J i) (cubeRate l J i))≤meshUpper J θ l := by
  unfold meshUpper meshMass
  rw [sum_mul]
  apply sum_le_sum
  intro i mem
  have v := cube_band_facts jp mem
  exact cubic_full_band_bound v.1 v.2.1 lp (by positivity) v.2.2.1 tn

#print axioms cubic_mesh_band_bound
end VolumePaper.MultiEnd

