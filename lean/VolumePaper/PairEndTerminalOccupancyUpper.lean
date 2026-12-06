import VolumePaper.PairEndTerminalOccupancyCounts
import VolumePaper.PairEndDirectLoads

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators
noncomputable section

theorem flat_cyclic_sum (m : ℕ) : ∑i : Fin 3,flatCyclicLoad m i=1+2/(m+1:ℝ) := by
  let C (i : Fin 3) := ((range m).filter fun j => j%3=i.val).card
  have cc : ∑i,C i=m := by
    have e := sum_fiberwise_of_maps_to (s:=range m) (t:=(univ:Finset (Fin 3)))
      (g:=fun j => (⟨j%3,by omega⟩ : Fin 3)) (fun j _ => mem_univ _) (fun _ => (1:ℕ))
    simp only [sum_const,nsmul_eq_mul,mul_one,card_range] at e
    refine (sum_congr rfl (fun i _ => ?_)).trans e
    exact congrArg Finset.card (by
      ext j
      simp [Fin.ext_iff])
  have pos : (m:ℝ)+1≠0 := by positivity
  change (∑i : Fin 3,((C i+1:ℕ):ℝ)/(m+1:ℝ))=_
  simp only [Nat.cast_add,Nat.cast_one,←sum_div,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←Nat.cast_sum,cc]
  field_simp [pos]
  ring

theorem flat_cyclic_range (m : ℕ) (i : Fin 3) : 1/3≤flatCyclicLoad m i ∧ flatCyclicLoad m i≤1 := by
  have divP : 0<(m:ℝ)+1 := by positivity
  unfold flatCyclicLoad
  rw [cyclic_count_eq]
  constructor
  · apply (le_div_iff₀ divP).mpr
    have N : m+1≤3*(((m+2-i.val)/3)+1) := by have := i.isLt; omega
    have E : (m:ℝ)+1≤3*((((m+2-i.val)/3+1:ℕ):ℝ)) := by exact_mod_cast N
    linarith only [E]
  · apply (div_le_iff₀ divP).mpr
    rw [one_mul]
    exact_mod_cast (show (m+2-i.val)/3+1≤m+1 by omega)

theorem normalizedPrefix_upper (m : ℕ) :
    normalizedPrefix m≤(1+2/(m+1:ℝ))/3 := by
  obtain ⟨pos,rt⟩ := flat_cyclic_occupancy_root m
  exact (three_load_root (flatCyclicLoad m) (1/(m+1:ℝ)) (normalizedPrefix m)
    (flat_cyclic_range m) (by positivity) pos
    (by rw [flat_cyclic_sum]; ring) rt).2.trans_eq (by ring)

#print axioms normalizedPrefix_upper
end
end VolumePaper.PairEnd
