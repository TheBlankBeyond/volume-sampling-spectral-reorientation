import VolumePaper.PairEndTerminalOccupancyCounts
import VolumePaper.PairEndTerminalOccupancyTransfer

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators
noncomputable section

def flatPrefixWeights {m : ℕ} (p : Fin (m+1)) (i : Fin (m+1)) : ℝ :=
  if i.val≤p.val then 1/(p.val+1 : ℝ) else 0

def cyclicTailLoads {m : ℕ} (v : Fin (m+1)→ℝ) (i : Fin 3) : ℝ :=
  v 0 + ∑ j : Fin m,if j.val%3=i.val then v j.succ else 0

def orderedTailExtension {m : ℕ} (v : Fin (m+1)→ℝ) (i : ℕ) : ℝ :=
  if h : i<m+1 then v ⟨i,h⟩ else 0

def sortedTailWeights {m : ℕ} (v : Fin (m+1)→ℝ) (p : Fin (m+1)) : ℝ :=
  (p.val+1)*(v p-orderedTailExtension v (p.val+1))

theorem sorted_tail_weights_nonneg {m : ℕ} (v : Fin (m+1)→ℝ) (o : Antitone v)
    (v0 : ∀ i,0≤v i) (p : Fin (m+1)) : 0≤sortedTailWeights v p := by
  unfold sortedTailWeights orderedTailExtension
  apply mul_nonneg (by positivity)
  split
  · exact sub_nonneg.mpr (o (show p.val≤p.val+1 by omega))
  · simpa using v0 p

private theorem sum_masked_differences (v : ℕ→ℝ) (i N : ℕ) :
    (∑ j∈range N,if i≤j then v j-v (j+1) else 0)=
      if i≤N then v i-v N else 0 := by
  induction N with
  | zero =>
    by_cases h : i≤0
    · have eq : i=0 := by omega
      simp [eq]
    · simp [h]
  | succ n ih =>
    rw [sum_range_succ,ih]
    by_cases h : i≤n
    · simp only [if_pos h,if_pos (h.trans (Nat.le_succ _))]
      ring
    · by_cases g : i≤n+1
      · have eq : i=n+1 := by omega
        simp [h,g,eq]
      · simp [h,g]

theorem sorted_tail_mixture {m : ℕ} (v : Fin (m+1)→ℝ) (i : Fin (m+1)) :
    v i=∑ p,sortedTailWeights v p*flatPrefixWeights p i := by
  have each (p : Fin (m+1)) :
      sortedTailWeights v p*flatPrefixWeights p i =
        if i.val≤p.val then orderedTailExtension v p.val-orderedTailExtension v (p.val+1) else 0 := by
    by_cases h : i.val≤p.val
    · simp only [sortedTailWeights,flatPrefixWeights,if_pos h,orderedTailExtension,dif_pos p.isLt]
      field_simp [show (p.val:ℝ)+1≠0 by positivity]
    · simp [sortedTailWeights,flatPrefixWeights,h]
  simp_rw [each]
  rw [Fin.sum_univ_eq_sum_range (fun p => if i.val≤p
    then orderedTailExtension v p-orderedTailExtension v (p+1) else 0),sum_masked_differences,
    if_pos i.isLt.le]
  simp [orderedTailExtension,i.isLt]

theorem flat_prefix_mass {m : ℕ} (p : Fin (m+1)) : ∑ i,flatPrefixWeights p i=1 := by
  unfold flatPrefixWeights
  rw [Fin.sum_univ_eq_sum_range (fun i => if i≤p.val then (1:ℝ)/(p.val+1) else 0),←sum_filter]
  have shape : ((range (m+1)).filter fun i => i≤p.val)=range (p.val+1) := by
    ext i
    simp only [mem_filter,mem_range]
    have h := p.isLt
    omega
  rw [shape,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    mul_one_div_cancel (by positivity : (p.val:ℝ)+1≠0)]

theorem sorted_tail_weights_mass {m : ℕ} (v : Fin (m+1)→ℝ) :
    ∑ p,sortedTailWeights v p=∑ i,v i := by
  calc
    _ = ∑ p,sortedTailWeights v p*(∑ i,flatPrefixWeights p i) := by simp only [flat_prefix_mass,mul_one]
    _ = ∑ i,∑ p,sortedTailWeights v p*flatPrefixWeights p i := by
      simp only [mul_sum]
      exact sum_comm
    _ = _ := sum_congr rfl (fun i _ => (sorted_tail_mixture v i).symm)

theorem cyclic_loads_linear_mixture {m : ℕ} (v : Fin (m+1)→ℝ) (i : Fin 3) :
    cyclicTailLoads v i=∑ p,sortedTailWeights v p*cyclicTailLoads (flatPrefixWeights p) i := by
  unfold cyclicTailLoads
  rw [sorted_tail_mixture v 0]
  simp_rw [mul_add,mul_sum]
  rw [sum_add_distrib]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases eq : j.val%3=i.val
  · simpa [eq] using sorted_tail_mixture v j.succ
  · simp [eq]

theorem flat_cyclic_loads_exact {m : ℕ} (p : Fin (m+1)) (i : Fin 3) :
    cyclicTailLoads (flatPrefixWeights p) i=flatCyclicLoad p.val i := by
  unfold cyclicTailLoads flatPrefixWeights flatCyclicLoad
  simp only [Fin.val_zero,zero_le,if_true,Fin.val_succ]
  have eqSum :
      (∑ j : Fin m, if j.val%3=i.val then (if j.val+1≤p.val then (1:ℝ)/(p.val+1) else 0) else 0) =
      ∑ j∈range m, if j%3=i.val then (if j+1≤p.val then (1:ℝ)/(p.val+1) else 0) else 0 :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ => if j%3=i.val then
      (if j+1≤p.val then (1:ℝ)/(p.val+1) else 0) else 0) m
  refine (congrArg (fun t : ℝ => 1/(p.val+1 : ℝ)+t) eqSum).trans ?_
  have collapse (j : ℕ) :
      (if j%3=i.val then (if j+1≤p.val then (1:ℝ)/(p.val+1) else 0) else 0) =
        (if j%3=i.val ∧ j+1≤p.val then (1:ℝ)/(p.val+1) else 0) := by
    split_ifs <;> simp_all
  simp_rw [collapse]
  rw [←sum_filter]
  have shape : ((range m).filter fun j => j%3=i.val ∧ j+1≤p.val)=
      ((range p.val).filter fun j => j%3=i.val) := by
    ext j
    simp only [mem_filter,mem_range]
    have h := p.isLt
    omega
  rw [shape,sum_const,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

/-- Terminal cyclic root control for the prescribed spectrum itself.
All flat prefixes participate, including the single-axis prefix. -/
theorem actual_terminal_cyclic_root_lower {m : ℕ} (v : Fin (m+1)→ℝ)
    (o : Antitone v) (v0 : ∀i,0≤v i) (v1 : ∑ i,v i=1) (a : 0<v 0)
    (z : ℝ) (zp : 0<z) (root : ∑ j,cyclicTailLoads v j/(z+2*cyclicTailLoads v j)=1) :
    normalizedPrefix m≤z := by
  apply terminal_occupancy_lower (sortedTailWeights v) (fun p i => flatCyclicLoad p.val i) (cyclicTailLoads v) z
    (sorted_tail_weights_nonneg v o v0) ((sorted_tail_weights_mass v).trans v1)
    (fun _ _ => flat_cyclic_load_pos _ _) _ _ zp root (fun i => flat_cyclic_occupancy_root i.val)
  · intro j
    unfold cyclicTailLoads
    exact add_pos_of_pos_of_nonneg a (sum_nonneg (fun i _ => by split <;> first | exact v0 _ | exact le_rfl))
  · intro j
    simp only [←flat_cyclic_loads_exact]
    exact cyclic_loads_linear_mixture v j

#print axioms actual_terminal_cyclic_root_lower
end
end VolumePaper.PairEnd
