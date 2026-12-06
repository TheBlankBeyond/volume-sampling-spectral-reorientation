import VolumePaper.FixedEndPairRefinedDiameter
import VolumePaper.FixedEndPairPlanarAsymptotic
import VolumePaper.PairEndPlanarFortyFiveScalar
import VolumePaper.PairEndPlanarReplicatedLower

namespace VolumePaper.FixedEnd.PairLocal
open Real Finset Filter VolumePaper.Model VolumePaper.PairEnd
open scoped Real BigOperators Classical Topology
noncomputable section

namespace RefinedClusterWitness
variable {n : ℕ} {C : ClusterRows n} {G : ℝ} (W : RefinedClusterWitness C G)
include W

private theorem slackTo_pos (g h : Fin 3) (i : C.Row g) : 0≤C.slackTo G g h i := by
  rw [C.slackTo_sum]; exact div_nonneg (sum_nonneg (fun j _ => W.slack_nonneg i j)) (Nat.cast_nonneg _)

private theorem slack_pos (g h : Fin 3) : 0≤C.ordinarySlack G g h :=
  div_nonneg (sum_nonneg (fun i _ => W.slackTo_pos g h i)) (Nat.cast_nonneg _)

theorem weight_bounds (hn : 45≤n) (g : Fin 3) (i : C.Row g) :
    (847/1047)/(C.card g:ℝ)≤C.q g i ∧ C.q g i≤(1153/953)/(C.card g:ℝ) := by
  have h := (W.mass_bands hn g).2.2.1
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr C.n_pos
  unfold ClusterRows.p ClusterRows.α at h
  rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff_of_pos_right np,div_le_div_iff_of_pos_right np] at h
  have c : 0<(C.card g:ℝ) := Nat.cast_pos.mpr (C.card_pos g)
  have r := W.leverage i
  unfold ClusterRows.q
  constructor
  · rw [div_le_div_iff₀ c (C.mass_pos g)]
    nlinarith only [h.2,mul_le_mul_of_nonneg_right r.1 c.le]
  · rw [div_le_div_iff₀ (C.mass_pos g) c]
    nlinarith only [h.1,mul_le_mul_of_nonneg_right r.2 c.le]

private theorem weighted_floor (hn : 45≤n) (g h : Fin 3) :
    65/100*C.ordinarySlack G g h≤C.weightedSlack G g h := by
  have H := cross_slack_weighted_lower (C.q g) (C.q h) (fun i j => angularSlack G C.t C.θ i j)
    (847/1047) (by norm_num) (fun i => (W.weight_bounds hn g i).1)
    (fun j => (W.weight_bounds hn h j).1) (fun i j => W.slack_nonneg i j)
  have E : (847/1047:ℝ)^2*C.ordinarySlack G g h≤C.weightedSlack G g h := by
    rw [C.ordinary_slack_eq,←mul_div_assoc]; exact H
  nlinarith only [E,W.slack_pos g h]

private theorem den_bounds (g h : Fin 3) (gh : g≠h) :
    106/100≤C.pairDen g h ∧ C.pairDen g h≤169/100 := by
  have avg (s : ℝ) : (∑i : C.Row g,∑j : C.Row h,C.q g i*C.q h j*s)=s := by
    simp_rw [←sum_mul,←mul_sum,C.q_sum,mul_one]; rw [C.q_sum,one_mul]
  have pos (i : C.Row g) (j : C.Row h) := mul_nonneg (C.q_pos _ i).le (C.q_pos _ j).le
  rw [C.pairDen_mean]
  exact ⟨(avg _).symm.le.trans (sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_left (W.forward_gap g h gh i j).1 (pos i j)))),
    (sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
    mul_le_mul_of_nonneg_left (W.forward_gap g h gh i j).2 (pos i j)))).trans_eq (avg _)⟩

private theorem incident (g : Fin 3) :
    C.ordinarySlack G g (g+1)+C.ordinarySlack G g (g+2)≤∑i,C.ordinarySlack G (crossAfter i) (crossBefore i) := by
  let s := C.ordinarySlack G
  have N (i j) : 0≤s i j := W.slack_pos i j
  have com (i j) : s i j=s j i := C.ordinary_slack_symm G i j
  have shape : (∑i,s (crossAfter i) (crossBefore i))=s 1 2+s 2 0+s 0 1 := by rw [Fin.sum_univ_three]; rfl
  change s g (g+1)+s g (g+2)≤∑i,s (crossAfter i) (crossBefore i)
  rw [shape]
  have g3 : g=0 ∨ g=1 ∨ g=2 := by fin_cases g <;> decide
  rcases g3 with rfl|rfl|rfl
  · change s 0 1+s 0 2≤_; linarith only [N 1 2,com 0 2]
  · change s 1 2+s 1 0≤_; linarith only [N 2 0,com 1 0]
  · change s 2 0+s 2 1≤_; linarith only [N 0 1,com 2 1]

theorem deficit (hn : 45≤n) (g : Fin 3) :
    let δ : ℝ := 26/1000
    let L := ∑i,C.ordinarySlack G (crossAfter i) (crossBefore i)
    0≤1-(C.X g^2+C.Y g^2) ∧ 1-(C.X g^2+C.Y g^2)≤(76/100)*δ*L ∧
      1-(C.X g^2+C.Y g^2)≤δ^2 := by
  let δ : ℝ := 26/1000
  let u := C.slackTo G g (g+1)
  let v := C.slackTo G g (g+2)
  have dia := W.refined_diameter hn g
  have T (i j : C.Row g) : (194/100:ℝ)*|C.θ i-C.θ j|≤|(u i-u j)-(v i-v j)| := by
    have coeff : 194/100≤2*G*(728/1000)*(1-δ^2/24) := by dsimp only [δ]; linarith only [W.score]
    exact (mul_le_mul_of_nonneg_right coeff (abs_nonneg _)).trans (W.tangent δ g i j (dia i j))
  have dom := circle_mean_diameter_deficit (fun i : C.Row g => C.θ i) (C.q g) (C.q_sum g)
    (fun i => (C.q_pos _ i).le) δ dia
  have var := circle_weighted_slack_deficit (fun i : C.Row g => C.θ i) u v (C.q g)
    (194/100) δ (1153/953) (by norm_num) (by norm_num [δ]) (by norm_num)
    (W.slackTo_pos _ _) (W.slackTo_pos _ _) (fun i => (C.q_pos _ i).le) (C.q_sum g)
    (fun i => (W.weight_bounds hn g i).2) T dia
  have E :
      (1153/953:ℝ)^2*δ/(194/100)*((∑i,u i)+(∑i,v i))/(C.card g:ℝ) =
      ((1153/953:ℝ)^2/(194/100))*δ*(C.ordinarySlack G g (g+1)+C.ordinarySlack G g (g+2)) := by
    dsimp [ClusterRows.ordinarySlack,u,v,ClusterRows.card];ring
  change 1-(C.X g^2+C.Y g^2)≤(1153/953:ℝ)^2*δ/(194/100)*((∑i,u i)+(∑i,v i))/(C.card g:ℝ) at var
  rw [E] at var
  have N := add_nonneg (W.slack_pos g (g+1)) (W.slack_pos g (g+2))
  have I := W.incident g
  have D : 1-(C.X g^2+C.Y g^2)≤δ^2/2 := dom.2
  refine ⟨dom.1,?_,?_⟩ <;> dsimp only [δ] at * <;> linarith only [var,N,I,D]

theorem upper (hn : 45≤n) : G≤balancedFrameRoot n := by
  let b := balancedFrameRoot n
  let D (i) := C.pairDen (crossAfter i) (crossBefore i)
  let k (i) := C.ordinarySlack G (crossAfter i) (crossBefore i)
  let A (i) := C.weightedSlack G (crossAfter i) (crossBefore i)
  have Dband (i) : 106/100≤D i ∧ D i≤169/100 := by apply W.den_bounds; fin_cases i <;> decide
  have k0 i : 0≤k i := W.slack_pos _ _
  have bmin : 1333/1000≤b := by
    have n45 : (45:ℝ)≤n := by exact_mod_cast hn
    have n2 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤45) n45 2
    by_contra! h
    have d : (4/3-b)*(n:ℝ)^2≤46/100 := refined_balanced_deficit hn
    nlinarith only [d,n2,mul_nonneg (sub_nonneg.mpr h.le) (sq_nonneg (n:ℝ))]
  have lp : 0≤∑i,k i := sum_nonneg (fun i _ => k0 i)
  have h g := W.mass_bands hn g
  obtain ⟨_,cap,root⟩ := normalized_balanced_occupancy_root n (by omega) C.card C.card_total
  have cut i := fortyfive_planar_distortion C.α C.X C.Y (26/1000) (∑j,k j) C.α_sum
    (fun j => (h j).2.1) C.mean_cos C.mean_sin (by norm_num) le_rfl lp (W.deficit hn) i (Dband i).1
  exact fortyfive_planar_absorption C.p C.α D A k G b (26/1000) C.p_sum C.α_sum
    (fun j => (h j).2.2.2) (fun j => (h j).2.1) (fun j => (h j).2.2.1) bmin cap root
    (by norm_num) le_rfl Dband k0 (fun j => W.weighted_floor hn _ _) (fun j => C.weighted_slack_eq G _ _)
    (fun i => (cut i).1) (fun i => (cut i).2)
end RefinedClusterWitness

/-- The balanced rank-two projector in every dimension from 45 onwards. -/
theorem fortyfive_frame_upper {n : ℕ} (hn : 45≤n) : B n 2≤(n:ℝ)*balancedFrameRoot n := by
  unfold B
  apply csSup_le
  · obtain ⟨U,h⟩ := ProjectorLimit.exists_parseval (by omega : 2≤n)
    exact ⟨basisCost U,U,h,rfl⟩
  rintro _ ⟨U,hU,rfl⟩
  by_contra! h
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let G := basisCost U/(n:ℝ)
  have low : balancedFrameRoot n<G := (lt_div_iff₀ np).mpr (by simpa only [mul_comm] using h)
  have bound : (n:ℝ)*G≤basisCost U := by dsimp [G]; field_simp [np.ne']; exact le_rfl
  obtain ⟨C,_,W⟩ := refined_physical_cluster_witness hn U hU G low.le bound
  exact (not_lt_of_ge (W.upper hn)) low

theorem balanced_physical_frame_lower {n : ℕ} (hn : 3≤n) : (n:ℝ)*balancedFrameRoot n≤B n 2 := by
  let p := singletonCount n
  let h := doubleCount n
  obtain ⟨pp,hp,tot,_,_,_,_⟩ := balanced_counts n hn
  have t : p+h+h=n := by dsimp [p,h];omega
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  let P := (p:ℝ)/(n:ℝ)
  let H := (h:ℝ)/(n:ℝ)
  have r := occupancy_spec (div_pos (Nat.cast_pos.mpr hp) np) (div_pos (Nat.cast_pos.mpr pp) np)
  apply replicated_root_frame_lower hn (threeSize p h h) _ _ ((threeBlockEquiv p h h).trans (finCongr t))
  · change 1<1+occupancyRoot H P; linarith only [r.1]
  · rw [Fin.sum_univ_three]
    change P/(1+occupancyRoot H P-1+2*P)+H/(1+occupancyRoot H P-1+2*H)+H/(1+occupancyRoot H P-1+2*H)=1
    simp only [add_sub_cancel_left]
    have d : 2*H/(occupancyRoot H P+2*H)+P/(occupancyRoot H P+2*P)=1 := r.2
    linarith only [d,show 2*H/(occupancyRoot H P+2*H)=2*(H/(occupancyRoot H P+2*H)) by ring]
  · intro i; fin_cases i <;> simp [threeSize,p,h,pp,hp]
  · rw [Fin.sum_univ_three]; exact t

theorem fortyfive_balanced_frame {n : ℕ} (hn : 45≤n) : B n 2=(n:ℝ)*balancedFrameRoot n :=
  le_antisymm (fortyfive_frame_upper hn) (balanced_physical_frame_lower (by omega))

theorem fortyfive_direct_matched {n : ℕ} (hn : 45≤n) :
    let d := ((n:ℝ)-4+(n:ℝ)*balancedFrameRoot n)/(3*((n:ℝ)-2))
    Tendsto (fun t => rho (matchedSpectrum (Fin.castLEEmb (Nat.sub_le n 2)) t) 2)
      (𝓝[>] (0:ℝ)) (𝓝 d) ∧ C n 2≤d := by
  have h := projector_boundary (n:=n) (k:=2) (by decide) (by omega)
  have comp := Design.complement_basis_identity (n:=n) (d:=2) (by decide) (by omega) (Fin.castLEEmb (by omega))
  rw [comp,fortyfive_balanced_frame hn,Nat.cast_sub (by omega : 2≤n)] at h
  convert h using 1 <;> push_cast <;> ring_nf
end
end VolumePaper.FixedEnd.PairLocal
