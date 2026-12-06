import VolumePaper.FixedEndDustOrder
import VolumePaper.FixedEndBandMean

namespace VolumePaper.FixedEnd
open Finset VolumePaper.Model
open scoped BigOperators Classical Topology
noncomputable section

/-- The actual coefficients of exp(s z) ∏(1+a_j z), including s=0. -/
def trialCoefficientAt {r : ℕ} (a : Fin r → ℝ) (s : ℝ) (k : ℕ) : ℝ :=
  ∑ j∈(range (r+1)).filter (fun j => j≤k),
    elementary a j*(s^(k-j)/(k-j).factorial)

private theorem product_expansion {ι : Type*} [DecidableEq ι] (a : ι→ℝ) (L : List ι)
    (hn : L.Nodup) (Z : ℤ→ℝ) (k : ℤ) :
    headProduct (L.map a) Z k=
      ∑ S∈L.toFinset.powerset,(∏ j∈S,a j)*Z (k-S.card) := by
  induction L generalizing k with
  | nil => simp [headProduct]
  | cons i L ih =>
    obtain ⟨hl,nd⟩ := List.nodup_cons.mp hn
    have hi : i∉L.toFinset := by simpa using hl
    let U := L.toFinset.powerset
    have off (S) (hS : S∈U) : i∉S := fun h => hi ((mem_powerset.mp hS) h)
    have dis : Disjoint U (U.image (insert i)) := disjoint_left.mpr (by
      rintro S hS hu
      obtain ⟨T,ht,rfl⟩ := mem_image.mp hu
      exact off _ hS (mem_insert_self _ _))
    have inj : Set.InjOn (insert i) (↑U : Set (Finset ι)) := by
      intro S hS T hT e
      simpa [off _ hS,off _ hT] using congrArg (fun t : Finset ι => t.erase i) e
    simp only [List.map_cons,headProduct,ih nd,List.toFinset_cons,powerset_insert]
    rw [sum_union dis,sum_image inj,mul_sum]
    congr 1
    apply sum_congr rfl
    intro S hS
    rw [prod_insert (off _ hS),card_insert_of_notMem (off _ hS),Nat.cast_add,Nat.cast_one]
    rw [show k-(↑S.card+1)=k-1-↑S.card by omega]
    ring

theorem trial_head_product {r : ℕ} (a : Fin r → ℝ) (s : ℝ) (k : ℕ) :
    headProduct (List.ofFn a) (poissonCoefficient s) k=trialCoefficientAt a s k := by
  rw [List.ofFn_eq_map,product_expansion a _ (List.nodup_finRange r)]
  have all : (List.finRange r).toFinset=univ := by ext j; simp
  rw [all,powerset_card_disjiUnion,sum_disjiUnion]
  simp only [card_univ,Fintype.card_fin,trialCoefficientAt,sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases hj : j≤k
  · rw [if_pos hj,elementary,sum_mul]
    apply sum_congr rfl
    intro B hB
    rw [(mem_powersetCard.mp hB).2,poissonCoefficient,if_neg (by omega),show ((k:ℤ)-j).toNat=k-j by omega]
  · rw [if_neg hj]
    apply sum_eq_zero
    intro B hB
    rw [(mem_powersetCard.mp hB).2,poissonCoefficient,if_pos (by omega),mul_zero]

theorem trial_coefficient_unit {r : ℕ} (a : Fin r → ℝ) (k : ℕ) :
    trialCoefficientAt a 1 k=trialCoefficient a k := by
  simp only [trialCoefficientAt,trialCoefficient,one_pow,one_div]

theorem trial_coefficient_at_zero {r : ℕ} (a : Fin r → ℝ) {k : ℕ} (hk : k≤r) :
    trialCoefficientAt a 0 k=elementary a k := by
  unfold trialCoefficientAt
  rw [sum_eq_single k]
  · simp
  · intro j hj hn
    have lt := lt_of_le_of_ne (mem_filter.mp hj).2 hn
    simp [show k-j≠0 by omega]
  · simp [hk]

theorem trial_coefficient_continuous {r : ℕ} (a : Fin r → ℝ) (k : ℕ) :
    Continuous (fun s => trialCoefficientAt a s k) := by
  unfold trialCoefficientAt
  fun_prop

end
end VolumePaper.FixedEnd
