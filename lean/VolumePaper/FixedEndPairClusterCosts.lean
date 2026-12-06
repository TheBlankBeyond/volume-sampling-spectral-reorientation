import VolumePaper.FixedEndPairClusterWitness

namespace VolumePaper.FixedEnd.PairLocal
open Real Finset
open scoped Real BigOperators
noncomputable section
namespace ClusterRows
variable {n : ℕ} (C : ClusterRows n)

def pairDen (g h : Fin 3) : ℝ := 1-(C.X g*C.X h+C.Y g*C.Y h)
def rowSlack (G : ℝ) (g h : Fin 3) (i : C.Row g) (j : C.Row h) : ℝ :=
  (C.t i)⁻¹+(C.t j)⁻¹-G*(1-cos (C.θ i-C.θ j))
def slackTo (G : ℝ) (g h : Fin 3) (i : C.Row g) : ℝ :=
  groupSlack G (C.θ i) (C.t i)⁻¹ (C.uniform h) (fun j => C.θ j) (fun j => (C.t j)⁻¹)

theorem pairDen_mean (g h : Fin 3) :
    C.pairDen g h=∑i : C.Row g,∑j : C.Row h,C.q g i*C.q h j*(1-cos (C.θ i-C.θ j)) := by
  unfold pairDen X Y
  simp_rw [Real.cos_sub,show ∀(i:C.Row g) (j:C.Row h),C.q g i*C.q h j*(1-(cos (C.θ i)*cos (C.θ j)+sin (C.θ i)*sin (C.θ j)))=
    (C.q g i*C.q h j-(C.q g i*cos (C.θ i))*(C.q h j*cos (C.θ j)))-(C.q g i*sin (C.θ i))*(C.q h j*sin (C.θ j)) by intro i j; ring,
    sum_sub_distrib,←mul_sum,←sum_mul,C.q_sum,one_mul]
  ring

theorem pairDen_comm (g h : Fin 3) : C.pairDen g h=C.pairDen h g := by unfold pairDen; ring

theorem slackTo_sum (G : ℝ) (g h : Fin 3) (i : C.Row g) :
    C.slackTo G g h i=(∑ j : C.Row h,C.rowSlack G g h i j)/(C.card h:ℝ) := by
  unfold slackTo groupSlack uniform rowSlack
  rw [Finset.sum_div]
  exact sum_congr rfl (fun j _ => by ring)

end ClusterRows
namespace ClusterWitness
variable {n : ℕ} {C : ClusterRows n} {G : ℝ} (W : ClusterWitness C G)

include W

theorem cross_den_band (g : Fin 3) : 1≤C.pairDen g (g+1) ∧ C.pairDen g (g+1)≤2 := by
  have abs (s : ℝ) : (∑i : C.Row g,∑j : C.Row (g+1),C.q g i*C.q (g+1) j*s)=s := by
    simp_rw [←sum_mul,←mul_sum,C.q_sum,mul_one]; rw [C.q_sum,one_mul]
  have pos (i : C.Row g) (j : C.Row (g+1)) : 0≤C.q g i*C.q (g+1) j := mul_nonneg (C.q_pos _ _).le (C.q_pos _ _).le
  have terms (i : C.Row g) (j : C.Row (g+1)) : 1≤1-cos (C.θ i-C.θ j) ∧ 1-cos (C.θ i-C.θ j)≤2 := by
    rw [←Real.cos_neg,neg_sub]
    exact ⟨by linarith only [(W.forward g i j).2],by linarith only [Real.neg_one_le_cos (C.θ j-C.θ i)]⟩
  rw [C.pairDen_mean]
  constructor
  · calc
      _ = _ := (abs 1).symm
      _ ≤ _ := sum_le_sum (fun i _ => sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (terms i j).1 (pos i j)))
  · calc
      _ ≤ _ := sum_le_sum (fun i _ => sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (terms i j).2 (pos i j)))
      _ = _ := abs 2

theorem weight_band (g : Fin 3) (i : C.Row g) :
    (9/11)/(C.card g:ℝ)≤C.q g i ∧ C.q g i≤(11/9)/(C.card g:ℝ) := by
  convert C.group_weight_band (u:=9/10) (v:=11/10) (by norm_num) (fun i => (W.leverage i).1) (fun i => (W.leverage i).2) g i using 1 <;> norm_num

theorem exact_slack_tangent (one : 1≤G) (g : Fin 3) (i j : C.Row g) :
    |C.θ i-C.θ j|≤|(C.slackTo G g (g+1) i-C.slackTo G g (g+1) j)-
      (C.slackTo G g (g+2) i-C.slackTo G g (g+2) j)| := by
  let a := C.θ i
  let b := C.θ j
  let δ := 6*clusterExcess
  let k : C.Row (g+1) := ⟨C.anchor _,C.anchor_label _⟩
  let l : C.Row (g+2) := ⟨C.anchor _,C.anchor_label _⟩
  have H := signed_tangent_slack G a b (C.t i)⁻¹ (C.t j)⁻¹ (3/4) δ
    (by linarith only [one]) (by norm_num) (W.diameter g i j)
    (C.uniform (g+1)) (fun k => C.θ k) (fun k => (C.t k)⁻¹)
    (C.uniform (g+2)) (fun l => C.θ l) (fun l => (C.t l)⁻¹)
    (C.uniform_sum _) (C.uniform_sum _)
    (fun _ => one_div_nonneg.mpr (Nat.cast_nonneg _)) (fun _ => one_div_nonneg.mpr (Nat.cast_nonneg _))
    (fun k => (W.directed_midpoints g i j k l).1) (fun l => (W.directed_midpoints g i j k l).2)
  have coefficient : 1≤2*G*(3/4)*(1-δ^2/24) := by
    dsimp [δ,clusterExcess]; linarith only [one]
  have jle : |a-b|≤(2*G*(3/4)*(1-δ^2/24))*|a-b| := by simpa only [one_mul] using mul_le_mul_of_nonneg_right coefficient (abs_nonneg (a-b))
  exact jle.trans H

end ClusterWitness
end
end VolumePaper.FixedEnd.PairLocal

