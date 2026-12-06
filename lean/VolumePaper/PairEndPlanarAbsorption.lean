import VolumePaper.PairEndOccupancy

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators
noncomputable section

def coreCost (p x : Fin 3→ℝ) (i : Fin 3) : ℝ :=
  1-2*p i+(∑j,p j*x j)/x i

def coreCostWeight (p x : Fin 3→ℝ) (b : ℝ) (i : Fin 3) : ℝ :=
  p i*x i/(b-1+2*p i)

/-- The exact weighted bias. The expression on the right vanishes at
the root, and is nonpositive at any larger test value. -/
theorem core_cost_weighted_bias (p x : Fin 3→ℝ) (b : ℝ)
    (pp : ∀i,0<p i) (xp : ∀i,0<x i) (bp : 1<b) :
    (∀i,0<coreCostWeight p x b i) ∧
      ∑i,coreCostWeight p x b i*(coreCost p x i-b)=
        (∑j,p j*x j)*((∑i,p i/(b-1+2*p i))-1) := by
  have Dp (i) : 0<b-1+2*p i := by linarith only [bp,pp i]
  refine ⟨fun i => div_pos (mul_pos (pp i) (xp i)) (Dp i),?_⟩
  let C := ∑j,p j*x j
  have inv (i) : coreCostWeight p x b i*(coreCost p x i-b)=
      C*(p i/(b-1+2*p i))-p i*x i := by
    let d := b-1+2*p i
    have dn : d≠0 := (Dp i).ne'
    change p i*x i/d*(1-2*p i+C/x i-b)=C*(p i/d)-p i*x i
    rw [show 1-2*p i+C/x i-b= -d+C/x i by dsimp [d]; ring]
    field_simp [dn,(xp i).ne']
    ring
  simp_rw [inv]
  rw [sum_sub_distrib,←mul_sum,show ∑j,p j*x j=C from rfl]
  ring

theorem core_cost_exact_weighted_average (p x : Fin 3→ℝ) (b : ℝ)
    (pp : ∀i,0<p i) (xp : ∀i,0<x i) (bp : 1<b)
    (root : ∑i,p i/(b-1+2*p i)=1) :
    (∀i,0<coreCostWeight p x b i) ∧
      ∑i,coreCostWeight p x b i*(coreCost p x i-b)=0 := by
  obtain ⟨wp,bias⟩ := core_cost_weighted_bias p x b pp xp bp
  exact ⟨wp,by rw [bias,root,sub_self,mul_zero]⟩

/-- The same weights compare to any larger positive root. This permits
the balanced integer trial to be used directly in the absorption step. -/
theorem core_cost_weighted_comparison (p x : Fin 3→ℝ) (b : ℝ)
    (pp : ∀i,0<p i) (xp : ∀i,0<x i) (bp : 1<b)
    (root : ∑i,p i/(b-1+2*p i)≤1) :
    (∀i,0<coreCostWeight p x b i) ∧
      ∑i,coreCostWeight p x b i*(coreCost p x i-b)≤0 := by
  obtain ⟨wp,bias⟩ := core_cost_weighted_bias p x b pp xp bp
  exact ⟨wp,bias ▸ mul_nonpos_of_nonneg_of_nonpos
    (sum_nonneg (fun i _ => mul_nonneg (pp i).le (xp i).le)) (sub_nonpos.mpr root)⟩

/-- A pointwise approximation error proportional to the sum of the cross
slacks is absorbed by any strictly larger normalized lower weight. The
claimed estimate applies directly to the original normalized cost G. -/
theorem core_cost_absorbs_total_slack (p x e : Fin 3→ℝ) (b G E K : ℝ)
    (pp : ∀i,0<p i) (xp : ∀i,0<x i) (bp : 1<b)
    (root : ∑i,p i/(b-1+2*p i)≤1)
    (en : ∀i,0≤e i)
    (each : ∀i,G≤coreCost p x i+E*(∑j,e j)-K*e i)
    (absorb : ∀i,E*(∑j,coreCostWeight p x b j)≤K*coreCostWeight p x b i) :
    G≤b := by
  classical
  obtain ⟨wp,avg⟩ := core_cost_weighted_comparison p x b pp xp bp root
  let w := coreCostWeight p x b
  let D := ∑i,w i
  let Q := ∑i,e i
  have Dp : 0<D := sum_pos (fun i _ => wp i) univ_nonempty
  have ineq (i) : w i*(G-b)≤w i*(coreCost p x i-b)+w i*(E*Q)-K*(w i*e i) := by
    have h := mul_le_mul_of_nonneg_left (each i) (wp i).le
    linarith only [show w i*G≤w i*(coreCost p x i+E*Q-K*e i) from h]
  have sumI := sum_le_sum (s:=univ) (fun i _ => ineq i)
  rw [sum_sub_distrib,sum_add_distrib,←sum_mul,←sum_mul,←mul_sum] at sumI
  change D*(G-b)≤(∑i,w i*(coreCost p x i-b))+D*(E*Q)-K*(∑i,w i*e i) at sumI
  have h := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_right (absorb i) (en i))
  simp_rw [mul_assoc K] at h
  rw [←mul_sum,←mul_sum] at h
  change (E*D)*Q≤K*(∑i,w i*e i) at h
  have H : D*(G-b)≤0 := by nlinarith only [sumI,h,avg]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right H Dp)

#print axioms core_cost_exact_weighted_average
#print axioms core_cost_absorbs_total_slack
end
end VolumePaper.PairEnd
