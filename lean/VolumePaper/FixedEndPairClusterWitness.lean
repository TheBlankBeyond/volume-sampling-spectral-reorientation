import VolumePaper.FixedEndPairClusterRows
import VolumePaper.FixedEndPairGroupPartition
import VolumePaper.FixedEndPairIdealBands

namespace VolumePaper.FixedEnd.PairLocal
open VolumePlanar VolumePaper.Model Finset Real Filter
open scoped Real BigOperators Topology
noncomputable section

/-- Quantified numerical margins for the asymptotic planar upper proof. -/
def clusterExcess : ℝ := 1/1000000

structure ClusterWitness {n : ℕ} (C : ClusterRows n) (G : ℝ) : Prop where
  leverage : ∀i,9/10≤C.t i ∧ C.t i≤11/10
  slack : ∀i j,G*(1-cos (C.θ i-C.θ j))≤1/(C.t i)+1/(C.t j)
  near : ∀i,|C.θ i-idealHeading (C.label i)|≤5*clusterExcess
  diameter : ∀g,∀i j : C.Row g,|C.θ i-C.θ j|≤6*clusterExcess

theorem physical_cluster_witness :
    ∀ᶠ n : ℕ in atTop,∀ (U : RMat n 2),Parseval U → ∀G : ℝ,
      1+PairEnd.occupancyRoot ((doubleCount n:ℝ)/(n:ℝ)) ((singletonCount n:ℝ)/(n:ℝ))≤G →
      (n:ℝ)*G≤basisCost U → ∃C : ClusterRows n,(∀i,C.t i=(n:ℝ)*lev (U · 0) (U · 1) i/2) ∧ ClusterWitness C G := by
  let e := clusterExcess
  let T := 2*π/3+e
  have ep : 0<e := by norm_num [e,clusterExcess]
  have E : 8*e<2*π/3 := by dsimp [e,clusterExcess]; linarith only [Real.two_le_pi]
  have eqL : 2*π-2*T=2*π/3-2*e := by dsimp [T]; ring
  have eqR : 3*T-2*π=3*e := by dsimp [T]; ring
  have clusters := near_optimal_frame_clusters T (by dsimp [T]; linarith only [ep]) (by dsimp [T]; linarith only [E,Real.pi_pos])
  filter_upwards [eventually_ge_atTop 400,clusters] with n hn result
  intro U hU G low bound
  let i₀ : Fin n := ⟨0,by omega⟩
  obtain ⟨φ,i₁,i₂,a,r,tp,C,S,sl,ab,bc,ca,cover⟩ := result U hU G low bound i₀
  rw [eqL] at ab bc ca
  rw [eqR] at cover
  obtain ⟨g,θ,g0,g1,g2,_,_,_,trig,dc,R,I⟩ := lifted_cluster_partition φ i₀ i₁ i₂ e ep.le E a r ab bc ca cover
  let t i := (n:ℝ)*lev (U · 0) (U · 1) i/2
  have htotal : ∑i,t i=(n:ℝ) := by
    have raw : ∑i,lev (U · 0) (U · 1) i=2 := by
      have h₀ : VolumePlanar.inner (U · 0) (U · 0)=1 := by simpa using PairSharp.gram_entries hU 0 0
      have h₁ : VolumePlanar.inner (U · 1) (U · 1)=1 := by simpa using PairSharp.gram_entries hU 1 1
      simpa [lev,VolumePlanar.inner,sq,sum_add_distrib] using (show VolumePlanar.inner (U · 0) (U · 0)+VolumePlanar.inner (U · 1) (U · 1)=2 by rw [h₀,h₁]; norm_num)
    simp only [t,←sum_div,←mul_sum,raw]; ring
  let F : ClusterRows n := {
    label:=g,anchor:=![i₀,i₁,i₂],anchor_label:=by intro i; fin_cases i <;> first | exact g0 | exact g1 | exact g2
    t:=t,θ:=θ,t_pos:=tp,total:=htotal,
    center_cos:=by simpa only [fun i => (trig i).1] using C,
    center_sin:=by simpa only [fun i => (trig i).2] using S }
  have V := (physical_leverage_concentration (show 4≤n by omega) U hU G low bound).2
  have n4 : (400:ℝ)≤n := by exact_mod_cast hn
  have rhs : (4:ℝ)/(n:ℝ)≤(1/10)^2 := (div_le_iff₀ (by linarith only [n4])).2 (by linarith only [n4])
  refine ⟨F,fun _ => rfl,?_,?_,I,?_⟩
  · intro i
    have sq : (t i-1)^2≤(1/10)^2 := (V i).trans rhs
    have abs := (sq_le_sq).mp sq
    rw [abs_of_nonneg (by norm_num : (0:ℝ)≤1/10)] at abs
    change 9/10≤t i ∧ t i≤11/10
    exact ⟨by linarith only [(abs_le.mp abs).1],by linarith only [(abs_le.mp abs).2]⟩
  · intro i j
    change G*(1-cos (θ i-θ j))≤_
    rw [dc]
    exact sl i j
  · intro j i k
    have A := R (i:Fin n)
    have B := R (k:Fin n)
    rw [show g (i:Fin n)=j from i.property] at A
    rw [show g (k:Fin n)=j from k.property] at B
    change |θ (i:Fin n)-θ (k:Fin n)|≤6*e
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp A).1,(abs_le.mp B).2],by linarith only [(abs_le.mp A).2,(abs_le.mp B).1]⟩

namespace ClusterWitness
variable {n : ℕ} {C : ClusterRows n} {G : ℝ} (W : ClusterWitness C G)

include W

theorem forward (g : Fin 3) (i : C.Row g) (j : C.Row (g+1)) :
    3/4≤sin (C.θ j-C.θ i) ∧ cos (C.θ j-C.θ i)≤0 := by
  apply ideal_cross_band g (E:=5*clusterExcess) (by norm_num [clusterExcess])
  · simpa only [i.property] using W.near i
  · simpa only [j.property] using W.near j

theorem directed_midpoints (g : Fin 3) (i j : C.Row g) (k : C.Row (g+1)) (l : C.Row (g+2)) :
    3/4≤sin (C.θ k-(C.θ i+C.θ j)/2) ∧ sin (C.θ l-(C.θ i+C.θ j)/2)≤-(3/4) := by
  apply midpoint_ideal_band g (E:=5*clusterExcess) (by norm_num [clusterExcess])
  · simpa only [i.property] using W.near i
  · simpa only [j.property] using W.near j
  · simpa only [k.property] using W.near k
  · simpa only [l.property] using W.near l

theorem populations (g : Fin 3) : (1/4≤C.α g ∧ C.α g≤2/5) ∧ (1/5≤C.p g ∧ C.p g≤1/2) := by
  have B := C.α_sine_bounds (σ:=3/4) (by norm_num) (fun j i k => (W.forward j i k).1) g
  have H := C.p_α_band (fun i => (W.leverage i).1) (fun i => (W.leverage i).2) g
  norm_num at B
  exact ⟨⟨by linarith only [B.1],by linarith only [B.2]⟩,by linarith only [B.1,H.2],by linarith only [B.2,H.1]⟩

end ClusterWitness
end
end VolumePaper.FixedEnd.PairLocal

