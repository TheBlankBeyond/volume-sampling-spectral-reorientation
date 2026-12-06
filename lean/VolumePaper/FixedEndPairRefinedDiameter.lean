import VolumePaper.FixedEndPairRefinedBands

namespace VolumePaper.FixedEnd.PairLocal
open Real Finset PairEnd
open scoped Real BigOperators Classical
noncomputable section

namespace ClusterRows
variable {n : ℕ} (C : ClusterRows n)

/-- Two cross blocks from one group are disjoint sets of unordered row pairs. -/
theorem incident_blocks_le {F : Fin n→Fin n→ℝ} (F0 : ∀ i j,0≤F i j)
    (sym : ∀ i j,F i j=F j i) (zero : ∀i,F i i=0) (g : Fin 3) :
    (∑i : C.Row g,∑j : C.Row (g+1),F i j)+(∑i : C.Row g,∑j : C.Row (g+2),F i j)≤
    ∑i,∑j,if i<j then F i j else 0 := by
  let b (g h : Fin 3) := ∑i : C.Row g,∑j : C.Row h,F i j
  have pos g h : 0≤b g h := sum_nonneg (fun i _ => sum_nonneg (fun j _ => F0 i j))
  have commute g h : b g h=b h g := by
    dsimp [b]; rw [sum_comm]; exact sum_congr rfl (fun j _ => sum_congr rfl (fun i _ => sym i j))
  have whole : (∑g,∑h,b g h)=∑i,∑j,F i j := by
    dsimp [b]
    have rows (g : Fin 3) : (∑h,∑i : C.Row g,∑j : C.Row h,F i j)=∑i : C.Row g,∑j,F i j := by
      rw [sum_comm]
      exact sum_congr rfl (fun i _ => C.regroup (F i))
    simp_rw [rows]
    exact C.regroup (fun i => ∑j,F i j)
  rw [sorted_triangle_symmetric F sym zero,←whole]
  change b g (g+1)+b g (g+2)≤_
  simp only [Fin.sum_univ_three]
  have rot : g=0 ∨ g=1 ∨ g=2 := by fin_cases g <;> decide
  rcases rot with rfl|rfl|rfl
  · change b 0 1+b 0 2≤_
    linarith only [pos 0 0,pos 1 1,pos 2 2,pos 1 2,pos 2 1,commute 0 1,commute 0 2]
  · change b 1 2+b 1 0≤_
    linarith only [pos 0 0,pos 1 1,pos 2 2,pos 0 2,pos 2 0,commute 1 2,commute 1 0]
  · change b 2 0+b 2 1≤_
    linarith only [pos 0 0,pos 1 1,pos 2 2,pos 0 1,pos 1 0,commute 2 0,commute 2 1]
end ClusterRows

namespace RefinedClusterWitness
variable {n : ℕ} {C : ClusterRows n} {G : ℝ} (W : RefinedClusterWitness C G)
include W

theorem slack_nonneg (i j : Fin n) : 0≤angularSlack G C.t C.θ i j := by
  simpa only [angularSlack,sub_nonneg,one_div] using W.slack i j

theorem forward_gap (g h : Fin 3) (gh : g≠h) (i : C.Row g) (j : C.Row h) :
    106/100≤1-cos (C.θ i-C.θ j) ∧ 1-cos (C.θ i-C.θ j)≤169/100 := by
  have rot : h=g+1 ∨ g=h+1 := by fin_cases g <;> fin_cases h <;> first | decide | exact False.elim (gh rfl)
  rcases rot with rfl|rfl
  · rw [show cos (C.θ i-C.θ j)=cos (C.θ j-C.θ i) by rw [←cos_neg,neg_sub]]
    exact (W.forward _ i j).2
  · exact (W.forward _ j i).2

theorem crossed_rows (hn : 45≤n) (g : Fin 3) (i j : C.Row g) :
    C.slackTo G g (g+1) i+C.slackTo G g (g+2) j≤50/1000 := by
  let s := angularSlack G C.t C.θ
  let F (i j : Fin n) := (C.t i)^2*(C.t j)^2*(1-cos (C.θ i-C.θ j))*s i j
  have sym (i j : Fin n) : F i j=F j i := by
    dsimp [F,s,angularSlack]; rw [show cos (C.θ j-C.θ i)=cos (C.θ i-C.θ j) by rw [←cos_neg,neg_sub]]; ring
  have F0 (i j : Fin n) : 0≤F i j :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sub_nonneg.mpr (cos_le_one _))) (W.slack_nonneg i j)
  have base := (C.incident_blocks_le F0 sym (fun i => by simp [F]) g).trans W.totalSlack
  let z := (596/1000:ℝ)*(106/100)
  have row (h : Fin 3) (gh : g≠h) (u : C.Row g) :
      11*z*C.slackTo G g h u≤∑a : C.Row g,∑k : C.Row h,F a k := by
    have pt (k : C.Row h) : z*s u k≤F u k := by
      have uk : (u:Fin n)≠k := fun eq => gh (u.property.symm.trans ((congrArg C.label eq).trans k.property))
      have w := mul_le_mul (W.pair u k uk).2 (W.forward_gap g h gh u k).1 (by norm_num) (sq_nonneg _)
      have r := mul_le_mul_of_nonneg_right w (W.slack_nonneg u k)
      dsimp [F,z,s] at *
      nlinarith only [r]
    have cap := sum_le_sum (s:=univ) (fun k _ => pt k)
    rw [←mul_sum] at cap
    have p : 0≤C.slackTo G g h u := by
      rw [C.slackTo_sum]
      exact div_nonneg (sum_nonneg (fun k _ => W.slack_nonneg u k)) (Nat.cast_nonneg _)
    have num : C.slackTo G g h u*(C.card h:ℝ)=∑k : C.Row h,s u k := by
      rw [C.slackTo_sum,div_mul_cancel₀ _ (Nat.cast_pos.mpr (C.card_pos h)).ne']; rfl
    have cnt : (11:ℝ)≤C.card h := by exact_mod_cast (W.mass_bands hn h).1
    have rc := mul_le_mul_of_nonneg_right cnt (mul_nonneg (show 0≤z by norm_num [z]) p)
    rw [←num] at cap
    apply le_trans _ (single_le_sum (f:=fun a : C.Row g => ∑k : C.Row h,F a k)
      (fun a _ => sum_nonneg (fun k _ => F0 a k)) (mem_univ u))
    nlinarith only [rc,cap]
  have first := row (g+1) (by fin_cases g <;> decide) i
  have second := row (g+2) (by fin_cases g <;> decide) j
  dsimp only [z] at first second
  linarith only [first,second,base]

theorem tangent (δ : ℝ) (g : Fin 3) (i j : C.Row g) (bound : |C.θ i-C.θ j|≤δ) :
    2*G*(728/1000)*(1-δ^2/24)*|C.θ i-C.θ j|≤
      |(C.slackTo G g (g+1) i-C.slackTo G g (g+1) j)-
       (C.slackTo G g (g+2) i-C.slackTo G g (g+2) j)| := by
  let k : C.Row (g+1) := ⟨C.anchor _,C.anchor_label _⟩
  let l : C.Row (g+2) := ⟨C.anchor _,C.anchor_label _⟩
  exact signed_tangent_slack G (C.θ i) (C.θ j) (C.t i)⁻¹ (C.t j)⁻¹ (728/1000) δ
    (by linarith only [W.score]) (by norm_num) bound
    (C.uniform _) (fun a => C.θ a) (fun a => (C.t a)⁻¹)
    (C.uniform _) (fun a => C.θ a) (fun a => (C.t a)⁻¹)
    (C.uniform_sum _) (C.uniform_sum _) (fun _ => by unfold ClusterRows.uniform; positivity)
    (fun _ => by unfold ClusterRows.uniform; positivity)
    (fun a => (W.midpoint g i j a l).1) (fun a => (W.midpoint g i j k a).2)

theorem refined_diameter (hn : 45≤n) (g : Fin 3) (i j : C.Row g) : |C.θ i-C.θ j|≤26/1000 := by
  have pos (h : Fin 3) (k : C.Row g) : 0≤C.slackTo G g h k := by
    rw [C.slackTo_sum]; exact div_nonneg (sum_nonneg (fun a _ => W.slack_nonneg k a)) (Nat.cast_nonneg _)
  have up := W.crossed_rows hn g i j
  have down := W.crossed_rows hn g j i
  have rhs : |(C.slackTo G g (g+1) i-C.slackTo G g (g+1) j)-
       (C.slackTo G g (g+2) i-C.slackTo G g (g+2) j)|≤50/1000 :=
    abs_le.mpr ⟨by linarith only [down,pos (g+1) i,pos (g+2) j],by linarith only [up,pos (g+1) j,pos (g+2) i]⟩
  have first := (W.tangent 2 g i j (W.diameter g i j)).trans rhs
  have P := mul_le_mul_of_nonneg_right W.score (abs_nonneg (C.θ i-C.θ j))
  have small : |C.θ i-C.θ j|≤32/1000 := by nlinarith only [P,first]
  have second := (W.tangent (32/1000) g i j small).trans rhs
  nlinarith only [P,second]
end RefinedClusterWitness
end
end VolumePaper.FixedEnd.PairLocal
