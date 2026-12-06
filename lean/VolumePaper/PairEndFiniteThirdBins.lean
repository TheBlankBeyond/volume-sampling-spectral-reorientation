import VolumePaper.PairEndTerminalOccupancyMixture
import VolumePaper.PairEndFiniteCyclic

namespace VolumePaper.PairEnd
open Finset
noncomputable section

private theorem flat_third_bin {m p : ℕ} (size : m+2≤3*p) (j : Fin (m+3)) (i : Fin 3) :
    let w := flatPrefixWeights j
    let T := cyclicTailLoads w i-w 0
    1-w 0-w 1-w 2≤3*T ∧ 1-w 0-w 1-(2*p-1)*w 2≤T := by
  let c := (j.val+2-i.val)/3
  have iv : i.val≤2 := by omega
  have jv : j.val≤3*p := by have := j.isLt;omega
  have la : j.val≤3*c+2 := by dsimp [c];omega
  have lb : j.val≤c+2*p := by dsimp [c];omega
  have ra : (j.val:ℝ)≤3*(c:ℝ)+2 := by exact_mod_cast la
  have rb : (j.val:ℝ)≤c+2*(p:ℝ) := by exact_mod_cast lb
  have cp : (0:ℝ)≤c := by positivity
  have pp : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
  have two : ((2:Fin (m+3)):ℕ)=2 := rfl
  have form : cyclicTailLoads (flatPrefixWeights j) i=((c:ℝ)+1)/((j.val:ℝ)+1) := by
    rw [flat_cyclic_loads_exact,flatCyclicLoad,cyclic_count_eq]
    push_cast;rfl
  dsimp only
  rw [form]
  simp only [flatPrefixWeights,Fin.val_zero,Fin.val_one,two,Nat.zero_le,if_true]
  have den : 0<(j.val:ℝ)+1 := by positivity
  by_cases a : 1≤j.val
  · rw [if_pos a]
    by_cases b : 2≤j.val
    · rw [if_pos b]
      constructor <;> field_simp [den.ne'] <;> linarith only [ra,rb]
    · rw [if_neg b]
      have e : (j.val:ℝ)=1 := by exact_mod_cast (show j.val=1 by omega)
      constructor <;> field_simp [den.ne'] <;> linarith only [e,cp]
  · rw [if_neg a,if_neg (by omega : ¬2≤j.val)]
    have e : (j.val:ℝ)=0 := by exact_mod_cast (show j.val=0 by omega)
    constructor <;> field_simp [den.ne'] <;> linarith only [e,cp]

/-- Two additional finite cyclic-bin floors using the third largest tail
    weight. Every flat prefix satisfies the bounds by a residue-class count. -/
theorem third_tail_bin_floors {m p : ℕ} (size : m+2≤3*p)
    (w : Fin (m+3)→ℝ) (wp : ∀i,0≤w i) (ant : Antitone w) (mass : ∑i,w i=1) (i : Fin 3) :
    let T := cyclicTailLoads w i-w 0
    (1-w 0-w 1-w 2)/3≤T ∧ 1-w 0-w 1-(2*p-1)*w 2≤T := by
  let q := sortedTailWeights w
  have qp := sorted_tail_weights_nonneg w ant wp
  have total : (∑j,q j)=1 := (sorted_tail_weights_mass w).trans mass
  have base (j : Fin (m+3)) := flat_third_bin size j i
  have A := sorted_tail_mixture w 0
  have J := sorted_tail_mixture w 1
  have F := sorted_tail_mixture w 2
  have Y := cyclic_loads_linear_mixture w i
  have s := sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (base j).1 (qp j))
  have t := sum_le_sum (s:=univ) (fun j _ => mul_le_mul_of_nonneg_left (base j).2 (qp j))
  simp only [mul_sub,mul_one,sum_sub_distrib,mul_assoc] at s t
  have move (h : ℝ) (f : Fin (m+3)→ℝ) :
      (∑j,sortedTailWeights w j*(h*f j))=h*∑j,sortedTailWeights w j*f j := by
    rw [mul_sum];apply sum_congr rfl;intro j _;ring
  simp only [move] at s t
  change (∑j,sortedTailWeights w j)=1 at total
  simp only [←A,←J,←F,←Y,total] at s t
  dsimp only
  constructor <;> linarith only [s,t]

end
end VolumePaper.PairEnd

