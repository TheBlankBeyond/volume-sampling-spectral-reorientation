import VolumePaper.MultiEndTailBudget

namespace VolumePaper.MultiEnd
open Finset
open scoped BigOperators

/-- Extend a descending finite positive tail by zero in the manuscript's
one-sided rank convention. -/
noncomputable def extendedTail {m : ℕ} (v : Fin m → ℝ) (j : ℕ) :=
  if h : j<m then v ⟨j,h⟩ else 0

theorem extended_tail_antitone {m : ℕ} (v : Fin m → ℝ) (hv : ∀i,0≤v i) (hs : Antitone v) :
    Antitone (extendedTail v) := by
  intro a b le
  by_cases hb : b<m
  · simp only [extendedTail,dif_pos hb,dif_pos (le.trans_lt hb)]
    exact hs le
  · rw [extendedTail,dif_neg hb]
    dsimp only [extendedTail]
    split_ifs <;> first | apply hv | exact le_rfl

theorem extended_tail_total {m : ℕ} (v : Fin m → ℝ) :
    ∑j∈range m,extendedTail v j=∑j,v j := by
  rw [←Fin.sum_univ_eq_sum_range]
  simp [extendedTail]

/-- A small atom at the chosen prefix end forces enough physical tails
beyond 4b for all complementary directions and at least one remaining round.
Every atom after the first 4b then meets the direct-branch cap. -/
theorem split_tail_schedule {k m b s : ℕ} (hb : b=min k m) (bp : 0<b)
    (hs : 0<s) (sb : s≤b) (v : Fin m → ℝ) (hv : ∀i,0≤v i) (ord : Antitone v)
    (total : 1≤∑j,v j) (small : ∑j∈range s,extendedTail v j≤1/8)
    (atom : extendedTail v (s-1)<1/(32*(b:ℝ))) :
    b=k ∧ 4*b+s<m ∧
      (∑j∈range (4*b),extendedTail v j)≤1/4 ∧
      ∀j : Fin m,4*b≤j.val → v j≤1/(16*(b:ℝ)) := by
  let z := extendedTail v
  have dec : Antitone z := extended_tail_antitone v hv ord
  have br : 0<(b:ℝ) := by exact_mod_cast bp
  have window (n : ℕ) (ns : s≤n) : ∑j∈range n,z j≤1/8+(n:ℝ)/(32*(b:ℝ)) := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le ns
    rw [sum_range_add]
    have bd (i : ℕ) : z (s+i)≤1/(32*(b:ℝ)) :=
      (dec (show s-1≤s+i by omega)).trans atom.le
    have tail := sum_le_sum (s:=range u) (fun i _ => bd i)
    simp only [sum_const,card_range,nsmul_eq_mul] at tail
    have uu : (u:ℝ)≤(s+u:ℕ) := by exact_mod_cast Nat.le_add_left u s
    apply add_le_add small (tail.trans ?_)
    rw [←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right uu (by positivity)
  have pca : (∑j∈range m,z j)≥1 := by simpa only [z,extended_tail_total] using total
  have sm : s≤m := sb.trans (hb ▸ min_le_right k m)
  have more : 4*b+s<m := by
    by_contra! few
    have m5 : (m:ℝ)≤5*b := by exact_mod_cast (show m≤5*b by omega)
    have h := pca.trans (window m sm)
    have low : (m:ℝ)/(32*b) ≤ 5/32 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  have exactK : b=k := by omega
  have four := window (4*b) (by omega)
  push_cast at four
  have ratio : 4*(b:ℝ)/(32*b)=1/8 := by field_simp; ring
  rw [ratio] at four
  refine ⟨exactK,more,by linarith,?_⟩
  intro j hj
  have idx : s-1≤j.val := by omega
  have bound := (dec idx).trans atom.le
  rw [show z j.val=v j by simp [z,extendedTail,j.isLt]] at bound
  apply bound.trans
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

#print axioms split_tail_schedule
end VolumePaper.MultiEnd
