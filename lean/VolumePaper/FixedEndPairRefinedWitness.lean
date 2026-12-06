import VolumePaper.FixedEndPairRefinedAngles
import VolumePaper.FixedEndPairRefinedVariance
import VolumePaper.FixedEndPairClusterCosts
import VolumePaper.FixedEndPairPlanarTotalSlack

namespace VolumePaper.FixedEnd.PairLocal
open VolumePlanar VolumePaper.Model Finset Real
open scoped Real BigOperators
noncomputable section

structure RefinedClusterWitness {n : ℕ} (C : ClusterRows n) (G : ℝ) : Prop where
  score : 1333/1000≤G
  variance : (∑i,(C.t i-1)^2)*(n:ℝ)≤104/100
  leverage : ∀i,847/1000≤C.t i ∧ C.t i≤1153/1000
  pair : ∀i j,i≠j → 1/(C.t i)+1/(C.t j)≤2244/1000 ∧ 596/1000≤(C.t i*C.t j)^2
  slack : ∀i j,G*(1-cos (C.θ i-C.θ j))≤1/(C.t i)+1/(C.t j)
  gap : ∀g : Fin 3,∀i : C.Row g,∀j : C.Row (g+1),2*π-2*refinedAperture≤C.turnGap g i j ∧ C.turnGap g i j≤refinedAperture
  diameter : ∀g,∀i j : C.Row g,|C.θ i-C.θ j|≤2
  totalSlack : (∑i,∑j,if i<j then (C.t i)^2*(C.t j)^2*(1-cos (C.θ i-C.θ j))*
    PairEnd.angularSlack G C.t C.θ i j else 0)≤346/1000

theorem refined_physical_cluster_witness {n : ℕ} (hn : 45≤n) (U : RMat n 2) (hU : Parseval U)
    (G : ℝ) (low : balancedFrameRoot n≤G) (bound : (n:ℝ)*G≤basisCost U) :
    ∃C : ClusterRows n,(∀i,C.t i=(n:ℝ)*lev (U · 0) (U · 1) i/2) ∧ RefinedClusterWitness C G := by
  let i₀ : Fin n := ⟨0,by omega⟩
  let t i := (n:ℝ)*lev (U · 0) (U · 1) i/2
  obtain ⟨Gp,E,range,pairs⟩ := refined_variance_pairs hn U hU G low bound
  have τl i : 847/1000≤t i := (range i).1
  have tp i : 0<t i := (by norm_num : (0:ℝ)<847/1000).trans_le (τl i)
  obtain ⟨φ,a,r,C,S,sl,_,phase⟩ := frame_phase_bound_with_minors U hU i₀ G (847/1000) (by linarith only [Gp]) (by norm_num) τl bound
  have dots (i j : Fin n) : cos refinedAperture≤cos (φ i-φ j) := by
    rw [refined_cos]
    by_cases h : i=j
    · subst j; norm_num
    have J := (sl i j).trans (pairs i j h).1
    by_contra! bad
    have A : 1+137/200<1-cos (φ i-φ j) := by linarith only [bad]
    nlinarith only [J,mul_lt_mul_of_pos_left A (show 0<G by linarith only [Gp]),Gp]
  have et := refined_excess_range
  let T := refinedAperture
  let e := refinedExcess
  have T0 : 0≤T := Real.arccos_nonneg _
  have Tπ : T<π := by dsimp [refinedExcess] at et; dsimp [T]; linarith only [et.2.1,Real.pi_pos]
  letI : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨b,c,ab,bc,ca,cover⟩ := PairEnd.centered_planar_clusters φ t tp C S i₀ a r T T0 Tπ dots
  have eqL : 2*π-2*T=2*π/3-2*e := by dsimp [e,T,refinedExcess]; ring
  have eqR : 3*T-2*π=3*e := by dsimp [e,T,refinedExcess]; ring
  have Te : T=2*π/3+e := by dsimp [e,T,refinedExcess]; ring
  rw [eqL,Te] at ab bc ca
  rw [eqR] at cover
  obtain ⟨g,θ,g0,g1,g2,sa,sb,sc,trig,dc,R,_⟩ :=
    lifted_cluster_partition φ i₀ b c e et.1.le et.2.1 a r ab bc ca cover
  have M : ∑i,t i=(n:ℝ) := by
    have h₀ := PairSharp.gram_entries hU 0 0
    have h₁ := PairSharp.gram_entries hU 1 1
    simp only [if_pos rfl] at h₀ h₁
    have full : ∑i,lev (U · 0) (U · 1) i=2 := by
      simpa [lev,VolumePlanar.inner,sq,sum_add_distrib] using (show VolumePlanar.inner (U · 0) (U · 0)+VolumePlanar.inner (U · 1) (U · 1)=2 by rw [h₀,h₁]; norm_num)
    simp only [t,←sum_div,←mul_sum,full]; ring
  let F : ClusterRows n := {
    label:=g,anchor:=![i₀,b,c],anchor_label:=by intro i; fin_cases i <;> first | exact g0 | exact g1 | exact g2
    t:=t,θ:=θ,t_pos:=tp,total:=M,
    center_cos:=by simpa only [fun i => (trig i).1] using C,
    center_sin:=by simpa only [fun i => (trig i).2] using S }
  let A := (![0,φ b,φ c] : Fin 3→ℝ)
  have seed (j : Fin 3) : 2*π/3-2*e≤A (j+1)+cycleTurn j-A j ∧ A (j+1)+cycleTurn j-A j≤2*π/3+e := by
    fin_cases j
    · change _≤φ b+0-0 ∧ φ b+0-0≤_; simpa only [add_zero,sub_zero] using ab
    · change _≤φ c+0-φ b ∧ φ c+0-φ b≤_; simpa only [add_zero] using bc
    · change _≤0+2*π-φ c ∧ 0+2*π-φ c≤_; simpa only [zero_add] using ca
  have H (j : Fin 3) (i : F.Row j) : |θ (i:Fin n)-A j|≤3*e := by
    simpa only [show g (i:Fin n)=j from i.property] using R (i:Fin n)
  have up (j : Fin 3) (u : F.Row j) (v : F.Row (j+1)) : F.turnGap j u v≤T := by
    have rad : |(θ v+cycleTurn j)-(A (j+1)+cycleTurn j)|≤3*e := by simpa using H _ v
    have pc : cos (2*π/3+e)≤cos ((θ v+cycleTurn j)-θ u) := by
      rw [←Te,show (θ v+cycleTurn j)-θ u=(θ v-θ u)+cycleTurn j by ring,cos_cycleTurn,dc]
      exact dots _ _
    have z := directed_arc_gap e (3*e) (A j) (A (j+1)+cycleTurn j) (θ u) (θ v+cycleTurn j)
      et.1.le (mul_nonneg (by norm_num) et.1.le) et.2.1 le_rfl (seed j) (H j u) rad pc
    exact (Te ▸ z.2)
  refine ⟨F,fun _ => rfl,Gp,E,range,pairs,?_,fun j i k => ⟨F.exact_gap_lower T up j i k,up j i k⟩,?_,?_⟩
  · intro i j
    change G*(1-cos (θ i-θ j))≤_
    rw [dc]; exact sl i j
  · intro j u v
    have hu := abs_le.mp (H j u)
    have hv := abs_le.mp (H j v)
    change |θ (u:Fin n)-θ (v:Fin n)|≤2
    exact abs_le.mpr ⟨by linarith only [hu.1,hv.2,et.2.2],by linarith only [hu.2,hv.1,et.2.2]⟩
  · have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have n45 : (45:ℝ)≤n := by exact_mod_cast hn
    have n2 : (45:ℝ)^2≤(n:ℝ)^2 := pow_le_pow_left₀ (by norm_num) n45 2
    have near : 4/3-(46/100)/(n:ℝ)^2≤G := by
      have z := (le_div_iff₀ (sq_pos_of_pos np)).mpr (refined_balanced_deficit hn)
      linarith only [z,low]
    have small : (104/100:ℝ)/(n:ℝ)^2≤1/1000 :=
      (div_le_iff₀ (sq_pos_of_pos np)).mpr (by linarith only [n2])
    have total := physical_planar_total_slack (by omega) U hU G (46/100) (104/100)
      (by linarith only [Gp]) (by norm_num) (by norm_num) near θ
      (fun i => by
        have z := tp i
        dsimp [t] at z
        exact (mul_pos_iff_of_pos_left np).mp ((div_pos_iff_of_pos_right (by norm_num : (0:ℝ)<2)).mp z))
      (fun i j => by rw [dc]; exact phase i j) ((le_div_iff₀ np).mpr E)
    exact total.trans (by linarith only [small])

end
end VolumePaper.FixedEnd.PairLocal

