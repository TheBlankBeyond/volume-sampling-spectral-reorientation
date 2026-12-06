import VolumePaper.FixedEndPairClusterCosts
import VolumePaper.FixedEndPairFrameLeverages
import VolumePaper.PairEndPlanarAsymptoticAbsorb
import VolumePaper.PairEndPlanarIntegerBalance
import VolumePaper.PairEndPlanarSlackVariation
import VolumePaper.PairEndPlanarCrossMean

namespace VolumePaper.FixedEnd.PairLocal
open Finset Real Filter VolumePaper.Model VolumePaper.PairEnd
open scoped Real BigOperators Topology Classical
noncomputable section

namespace ClusterRows
variable {n : ℕ} (C : ClusterRows n)

def ordinarySlack (G : ℝ) (g h : Fin 3) :=
  (∑i : C.Row g,C.slackTo G g h i)/(C.card g:ℝ)

def weightedSlack (G : ℝ) (g h : Fin 3) :=
  ∑i : C.Row g,∑j : C.Row h,C.q g i*C.q h j*angularSlack G C.t C.θ i j

theorem angular_slack_nonnegative {G : ℝ} (W : ClusterWitness C G) (i j : Fin n) :
    0≤angularSlack G C.t C.θ i j := by
  have h := W.slack i j
  unfold angularSlack
  simpa only [one_div,sub_nonneg] using h

theorem row_slack_nonnegative {G : ℝ} (W : ClusterWitness C G) (g h : Fin 3) (i : C.Row g) :
    0≤C.slackTo G g h i := by
  unfold slackTo groupSlack
  exact sum_nonneg (fun j _ => mul_nonneg (by unfold uniform; positivity)
    (C.angular_slack_nonnegative W i j))

theorem ordinary_slack_nonnegative {G : ℝ} (W : ClusterWitness C G) (g h : Fin 3) :
    0≤C.ordinarySlack G g h :=
  div_nonneg (sum_nonneg (fun i _ => C.row_slack_nonnegative W g h i)) (Nat.cast_nonneg _)

theorem ordinary_slack_eq (G : ℝ) (g h : Fin 3) :
    C.ordinarySlack G g h=(∑i : C.Row g,∑j : C.Row h,angularSlack G C.t C.θ i j)/
      ((C.card g:ℝ)*(C.card h:ℝ)) := by
  simp only [ordinarySlack,C.slackTo_sum,rowSlack,angularSlack,←sum_div,div_div,mul_comm]

theorem ordinary_slack_symm (G : ℝ) (g h : Fin 3) :
    C.ordinarySlack G g h=C.ordinarySlack G h g := by
  rw [C.ordinary_slack_eq,C.ordinary_slack_eq,mul_comm (C.card g:ℝ)]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold angularSlack
  rw [show cos (C.θ j-C.θ i)=cos (C.θ i-C.θ j) by rw [←cos_neg,neg_sub],add_comm]

theorem weighted_slack_floor {G : ℝ} (W : ClusterWitness C G) (g h : Fin 3) :
    C.ordinarySlack G g h/2≤C.weightedSlack G g h := by
  have qg := C.group_weight_band (u:=9/10) (v:=11/10) (by norm_num)
    (fun i => (W.leverage i).1) (fun i => (W.leverage i).2) g
  have qh := C.group_weight_band (u:=9/10) (v:=11/10) (by norm_num)
    (fun i => (W.leverage i).1) (fun i => (W.leverage i).2) h
  have H := cross_slack_weighted_lower (C.q g) (C.q h) (fun i j => angularSlack G C.t C.θ i j)
    ((9/10:ℝ)/(11/10)) (by norm_num) (fun i => (qg i).1) (fun j => (qh j).1)
    (fun i j => C.angular_slack_nonnegative W i j)
  have E : ((9/10:ℝ)/(11/10))^2*C.ordinarySlack G g h≤C.weightedSlack G g h := by
    rw [C.ordinary_slack_eq,←mul_div_assoc]
    exact H
  nlinarith only [E,C.ordinary_slack_nonnegative W g h]

theorem weighted_slack_eq (G : ℝ) (g h : Fin 3) :
    G*C.pairDen g h=C.p g/C.α g+C.p h/C.α h-C.weightedSlack G g h := by
  rw [C.count_mass_ratio,C.count_mass_ratio]
  exact leverage_weighted_cross_identity (fun i : C.Row g => C.t i) (fun j : C.Row h => C.t j)
    (fun i => C.θ i) (fun j => C.θ j) (fun i => C.t_pos i) (fun j => C.t_pos j) G

theorem cross_D_band {G : ℝ} (W : ClusterWitness C G) (g h : Fin 3) (ne : g≠h) :
    1≤C.pairDen g h ∧ C.pairDen g h≤2 := by
  have rot : h=g+1 ∨ g=h+1 := by fin_cases g <;> fin_cases h <;> first | decide | exact False.elim (ne rfl)
  rcases rot with rfl|rfl
  · exact W.cross_den_band g
  · rw [C.pairDen_comm]
    exact W.cross_den_band h

theorem cluster_relative_deficit {G : ℝ} (W : ClusterWitness C G) (Gmin : 5/4≤G) (g : Fin 3) :
    let δ := 6*clusterExcess
    0≤1-(C.X g^2+C.Y g^2) ∧
      1-(C.X g^2+C.Y g^2)≤δ*(C.ordinarySlack G g (g+1)+C.ordinarySlack G g (g+2)) ∧
      1-(C.X g^2+C.Y g^2)≤δ^2 := by
  let δ := 6*clusterExcess
  let u := C.slackTo G g (g+1)
  let v := C.slackTo G g (g+2)
  have Td : (3/2:ℝ)≤2*G*(3/4)*(1-δ^2/24) := by
    have H := mul_le_mul_of_nonneg_right Gmin (show 0≤2*(3/4:ℝ)*(1-δ^2/24) by norm_num [δ,clusterExcess])
    norm_num [δ,clusterExcess] at H ⊢
    linarith only [H]
  have T (i j : C.Row g) : (3/2:ℝ)*|C.θ i-C.θ j|≤|(u i-u j)-(v i-v j)| := by
    apply (mul_le_mul_of_nonneg_right Td (abs_nonneg _)).trans
    exact signed_tangent_slack G (C.θ i) (C.θ j) (C.t i)⁻¹ (C.t j)⁻¹ (3/4) δ
      (by linarith only [Gmin]) (by norm_num) (W.diameter g i j)
      (C.uniform (g+1)) (fun a => C.θ a) (fun a => (C.t a)⁻¹)
      (C.uniform (g+2)) (fun a => C.θ a) (fun a => (C.t a)⁻¹)
      (C.uniform_sum _) (C.uniform_sum _)
      (fun _ => by unfold uniform; positivity) (fun _ => by unfold uniform; positivity)
      (fun k => (W.directed_midpoints g i j k ⟨C.anchor (g+2),C.anchor_label (g+2)⟩).1)
      (fun k => (W.directed_midpoints g i j ⟨C.anchor (g+1),C.anchor_label (g+1)⟩ k).2)
  have dom := circle_mean_diameter_deficit (fun i : C.Row g => C.θ i) (C.q g) (C.q_sum g)
    (fun i => (C.q_pos _ i).le) δ (W.diameter g)
  have qmax i := (C.group_weight_band (u:=9/10) (v:=11/10) (by norm_num)
    (fun j => (W.leverage j).1) (fun j => (W.leverage j).2) g i).2
  have var := circle_weighted_slack_deficit (fun i : C.Row g => C.θ i) u v (C.q g)
    (3/2) δ ((11/10)/(9/10)) (by norm_num) (by norm_num [δ,clusterExcess]) (by norm_num)
    (C.row_slack_nonnegative W _ _) (C.row_slack_nonnegative W _ _) (fun i => (C.q_pos _ i).le)
    (C.q_sum g) qmax T (W.diameter g)
  change 0≤1-(C.X g^2+C.Y g^2) ∧ _ ∧ _
  have dc : 1-(C.X g^2+C.Y g^2)≤δ^2/2 := dom.2
  refine ⟨dom.1,?_,?_⟩
  swap
  · change 1-(C.X g^2+C.Y g^2)≤δ^2
    linarith only [dc,sq_nonneg δ]
  have E :
      ((11/10:ℝ)/(9/10))^2*δ/(3/2)*((∑i,u i)+(∑i,v i))/(C.card g:ℝ) =
      (((11/10:ℝ)/(9/10))^2/(3/2))*δ*(C.ordinarySlack G g (g+1)+C.ordinarySlack G g (g+2)) := by
    dsimp [ordinarySlack,u,v,card]
    ring
  change 1-(C.X g^2+C.Y g^2)≤
    ((11/10:ℝ)/(9/10))^2*δ/(3/2)*((∑i,u i)+(∑i,v i))/(C.card g:ℝ) at var
  rw [E] at var
  change 1-(C.X g^2+C.Y g^2)≤δ*_
  apply var.trans
  have N : 0≤δ*(C.ordinarySlack G g (g+1)+C.ordinarySlack G g (g+2)) :=
    mul_nonneg (by norm_num [δ,clusterExcess])
      (add_nonneg (C.ordinary_slack_nonnegative W _ _) (C.ordinary_slack_nonnegative W _ _))
  nlinarith only [mul_le_mul_of_nonneg_right
    (show ((11/10:ℝ)/(9/10))^2/(3/2)≤1 by norm_num) N]

end ClusterRows

private theorem cluster_incident_slack_bound {n : ℕ} {C : ClusterRows n} {G : ℝ}
    (W : ClusterWitness C G) (g : Fin 3) :
    C.ordinarySlack G g (g+1)+C.ordinarySlack G g (g+2)≤
      ∑i,C.ordinarySlack G (crossAfter i) (crossBefore i) := by
  let s := C.ordinarySlack G
  have N (i j) : 0≤s i j := C.ordinary_slack_nonnegative W i j
  have com (i j) : s i j=s j i := C.ordinary_slack_symm G i j
  have shape : (∑i,s (crossAfter i) (crossBefore i))=s 1 2+s 2 0+s 0 1 := by
    rw [Fin.sum_univ_three]
    rfl
  change s g (g+1)+s g (g+2)≤∑i,s (crossAfter i) (crossBefore i)
  rw [shape]
  have g3 : g=0 ∨ g=1 ∨ g=2 := by fin_cases g <;> decide
  rcases g3 with rfl|rfl|rfl
  · change s 0 1+s 0 2≤_
    linarith only [N 1 2,com 0 2]
  · change s 1 2+s 1 0≤_
    linarith only [N 2 0,com 1 0]
  · change s 2 0+s 2 1≤_
    linarith only [N 0 1,com 2 1]

/-- Every sufficiently high dimension has the balanced planar upper
bound, against all original real Parseval frames. The numerical onset
for the selection clause still requires the separate 45-row argument. -/
theorem eventual_physical_balanced_frame_upper :
    ∀ᶠ n : ℕ in atTop, B n 2≤(n:ℝ)*
      (1+occupancyRoot ((doubleCount n:ℝ)/(n:ℝ)) ((singletonCount n:ℝ)/(n:ℝ))) := by
  filter_upwards [eventually_ge_atTop 4,physical_cluster_witness] with n hn witness
  let b := 1+occupancyRoot ((doubleCount n:ℝ)/(n:ℝ)) ((singletonCount n:ℝ)/(n:ℝ))
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  unfold B
  apply csSup_le
  · obtain ⟨U,h⟩ := ProjectorLimit.exists_parseval (by omega : 2≤n)
    exact ⟨basisCost U,U,h,rfl⟩
  rintro y ⟨U,UP,rfl⟩
  by_contra! h
  let G := basisCost U/(n:ℝ)
  have Gbound : (n:ℝ)*G≤basisCost U := by dsimp [G]; field_simp [np.ne']; exact le_rfl
  have Gbad : b<G := (lt_div_iff₀ np).mpr (by simpa only [mul_comm] using h)
  obtain ⟨C,_,W⟩ := witness U UP G Gbad.le Gbound
  have Gmin : 5/4≤G := by
    have v := (balanced_frame_deficit hn).2
    have n4 : (4:ℝ)≤n := by exact_mod_cast hn
    have n2 : (4:ℝ)^2≤(n:ℝ)^2 := pow_le_pow_left₀ (by norm_num) n4 2
    have e : (4:ℝ)/(3*(n:ℝ)^2)≤1/12 := (div_le_iff₀ (by positivity)).mpr (by linarith only [n2])
    dsimp only [b] at Gbad
    linarith only [v,e,Gbad]
  let δ := 6*clusterExcess
  have δp : 0≤δ := by norm_num [δ,clusterExcess]
  have δs : δ≤1/10000 := by norm_num [δ,clusterExcess]
  let D (i) := C.pairDen (crossAfter i) (crossBefore i)
  let k (i) := C.ordinarySlack G (crossAfter i) (crossBefore i)
  let A (i) := C.weightedSlack G (crossAfter i) (crossBefore i)
  obtain ⟨bp,bcap,root⟩ := normalized_balanced_occupancy_root n (by omega) C.card C.card_total
  have Dband i : 1≤D i ∧ D i≤2 := by
    apply C.cross_D_band W
    fin_cases i <;> decide
  have k0 i : 0≤k i := C.ordinary_slack_nonnegative W _ _
  have Lp : 0≤∑i,k i := sum_nonneg (fun i _ => k0 i)
  have e g := C.cluster_relative_deficit W Gmin g
  have da (g) : 0≤1-(C.X g^2+C.Y g^2) ∧
       1-(C.X g^2+C.Y g^2)≤δ*(∑i,k i) ∧
       1-(C.X g^2+C.Y g^2)≤δ^2 := by
    exact ⟨(e g).1,(e g).2.1.trans (mul_le_mul_of_nonneg_left (cluster_incident_slack_bound W g) δp),(e g).2.2⟩
  have cut i := asymptotic_planar_distortion C.α C.X C.Y δ (∑i,k i) C.α_sum
    (fun g => (W.populations g).1) C.mean_cos C.mean_sin δp δs Lp da i (Dband i).1
  have final : G≤b := asymptotic_planar_absorption C.p C.α D A k G b δ C.p_sum C.α_sum
    (fun g => (W.populations g).2) (fun g => (W.populations g).1) bp bcap root δp δs Dband k0
    (fun i => C.weighted_slack_floor W _ _) (fun i => C.weighted_slack_eq G _ _)
    (fun i => (cut i).1) (fun i => (cut i).2)
  exact (not_lt_of_ge final) Gbad

#print axioms eventual_physical_balanced_frame_upper
end
end VolumePaper.FixedEnd.PairLocal
