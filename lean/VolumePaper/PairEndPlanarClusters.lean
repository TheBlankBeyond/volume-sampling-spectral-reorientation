import VolumePaper.PairEndDirectArc
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace VolumePaper.PairEnd
open Finset Real
open scoped Real BigOperators
noncomputable section

private theorem circle_distance_bound (T x : ℝ) (T0 : 0≤T) (Tp : T<π)
    (x0 : 0≤x) (x2 : x≤2*π) (bound : cos T≤cos x) :
    x≤T ∨ 2*π-T≤x := by
  by_cases px : x≤π
  · exact Or.inl (le_of_not_gt (fun h =>
      (not_lt_of_ge bound) (Real.strictAntiOn_cos ⟨T0,Tp.le⟩ ⟨x0,px⟩ h)))
  · have y0 : 0≤2*π-x := by linarith only [x2]
    have yp : 2*π-x≤π := by linarith only [le_of_not_ge px]
    have Y : cos T≤cos (2*π-x) := by simpa only [Real.cos_two_pi_sub] using bound
    exact Or.inr (by
      by_contra! h
      exact (not_lt_of_ge Y) (Real.strictAntiOn_cos ⟨T0,Tp.le⟩ ⟨y0,yp⟩ (by linarith only [h])))

private theorem centered_no_open_semicircle {ι : Type*} [Fintype ι] [Nonempty ι]
    (θ w : ι→ℝ) (wp : ∀ i,0<w i) (C : ∑ i,w i*cos (θ i)=0)
    (S : ∑ i,w i*sin (θ i)=0) :
    ¬(∃ h : ℝ,∀ i,0<cos (θ i-h)) := by
  rintro ⟨h,hp⟩
  have sum0 : ∑i,w i*cos (θ i-h)=0 := by
    simp_rw [Real.cos_sub,mul_add,←mul_assoc]
    rw [sum_add_distrib,←sum_mul,←sum_mul,C,S]
    ring
  have pp := sum_pos (s:=univ) (fun i _ => mul_pos (wp i) (hp i)) univ_nonempty
  linarith only [sum0,pp]

/-- A centered finite planar configuration whose pairs have angular distance
at most T has three actual anchor rows. The three successive angular gaps
lie in the short common interval [2π−2T,T], and every row is within angular
distance 3T−2π of an anchor. No compactness or limiting replacement is used. -/
theorem centered_planar_clusters {ι : Type*} [Fintype ι] [Nonempty ι]
    (θ w : ι→ℝ) (wp : ∀ i,0<w i) (C : ∑ i,w i*cos (θ i)=0)
    (S : ∑ i,w i*sin (θ i)=0) (i₀ : ι) (anchor : θ i₀=0)
    (phase : ∀ i,0≤θ i ∧ θ i≤2*π) (T : ℝ) (T0 : 0≤T) (Tp : T<π)
    (dot : ∀ i j,cos T≤cos (θ i-θ j)) :
    ∃ i₁ i₂ : ι,
      (2*π-2*T≤θ i₁ ∧ θ i₁≤T) ∧
      (2*π-2*T≤θ i₂-θ i₁ ∧ θ i₂-θ i₁≤T) ∧
      (2*π-2*T≤2*π-θ i₂ ∧ 2*π-θ i₂≤T) ∧
      ∀ i, θ i≤3*T-2*π ∨ 2*π-θ i≤3*T-2*π ∨
        |θ i-θ i₁|≤3*T-2*π ∨ |θ i-θ i₂|≤3*T-2*π := by
  classical
  have part (i) : θ i≤T ∨ 2*π-T≤θ i := circle_distance_bound T (θ i) T0 Tp
    (phase i).1 (phase i).2 (by simpa only [anchor,sub_zero] using dot i i₀)
  let low := (univ : Finset ι).filter (fun i => θ i≤T)
  let high := (univ : Finset ι).filter (fun i => 2*π-T≤θ i)
  have ln : low.Nonempty := ⟨i₀,mem_filter.mpr ⟨mem_univ _,anchor ▸ T0⟩⟩
  have hn : high.Nonempty := by
    by_contra hn
    apply centered_no_open_semicircle θ w wp C S
    refine ⟨T/2,fun i => Real.cos_pos_of_mem_Ioo ?_⟩
    have l : θ i≤T := (part i).resolve_right (fun r => hn ⟨i,mem_filter.mpr ⟨mem_univ _,r⟩⟩)
    have p := (phase i).1
    constructor <;> linarith only [Tp,l,p]
  obtain ⟨i₁,il,imax⟩ := exists_max_image low θ ln
  obtain ⟨i₂,iu,imin⟩ := exists_min_image high θ hn
  have U₁ := (mem_filter.mp il).2
  have L₂ := (mem_filter.mp iu).2
  have ord : θ i₁<θ i₂ := by linarith only [Tp,U₁,L₂]
  have gap : θ i₂-θ i₁≤π := by
    by_contra! hgap
    apply centered_no_open_semicircle θ w wp C S
    refine ⟨(θ i₁+θ i₂-2*π)/2,fun i => ?_⟩
    rcases part i with li|ui
    · have im := imax i (mem_filter.mpr ⟨mem_univ _,li⟩)
      apply Real.cos_pos_of_mem_Ioo
      have p := (phase i).1
      have r := (phase i₂).2
      constructor <;> linarith only [hgap,im,p,r,(phase i₁).1]
    · have im := imin i (mem_filter.mpr ⟨mem_univ _,ui⟩)
      rw [←Real.cos_sub_two_pi]
      apply Real.cos_pos_of_mem_Ioo
      have p := (phase i).2
      have q := (phase i₁).1
      have r := (phase i₂).2
      constructor <;> linarith only [hgap,im,p,q,r]
  have mid : θ i₂-θ i₁≤T := by
    by_contra! h
    exact (not_lt_of_ge (dot i₂ i₁))
      (Real.strictAntiOn_cos ⟨T0,Tp.le⟩ ⟨(sub_pos.mpr ord).le,gap⟩ h)
  have right : 2*π-θ i₂≤T := by linarith only [L₂]
  refine ⟨i₁,i₂,⟨by linarith only [mid,right],U₁⟩,⟨by linarith only [U₁,right],mid⟩,
    ⟨by linarith only [mid,U₁],right⟩,?_⟩
  intro i
  rcases part i with li|ui
  · have im := imax i (mem_filter.mpr ⟨mem_univ _,li⟩)
    have ll : 0≤θ i₂-θ i := by linarith only [ord,im]
    have uu : θ i₂-θ i≤2*π := by linarith only [(phase i₂).2,(phase i).1]
    rcases circle_distance_bound T _ T0 Tp ll uu (dot i₂ i) with small|large
    · exact Or.inr (Or.inr (Or.inl (abs_le.mpr ⟨by linarith only [small,mid,U₁,right],
        by linarith only [im,mid,U₁,right]⟩)))
    · exact Or.inl (by linarith only [large,mid,U₁])
  · have im := imin i (mem_filter.mpr ⟨mem_univ _,ui⟩)
    have ll : 0≤θ i-θ i₁ := by linarith only [ord,im]
    have uu : θ i-θ i₁≤2*π := by linarith only [(phase i).2,(phase i₁).1]
    rcases circle_distance_bound T _ T0 Tp ll uu (dot i i₁) with small|large
    · exact Or.inr (Or.inr (Or.inr (abs_le.mpr ⟨by linarith only [im,mid,U₁,right],
        by linarith only [small,mid,U₁,right]⟩)))
    · exact Or.inr (Or.inl (by linarith only [large,mid,right]))

#print axioms centered_planar_clusters
end
end VolumePaper.PairEnd
