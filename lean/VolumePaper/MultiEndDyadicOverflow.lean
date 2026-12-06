import VolumePaper.MultiEndTailSplit

namespace VolumePaper.MultiEnd
open Finset
open scoped BigOperators
noncomputable section

/-- The finite dyadic menu in the diverging-aspect direct branch. The
overflow is the first physical tail beyond the chosen active modes and
is exactly zero when the modes exhaust the tail. -/
theorem dyadic_tail_overflow {M η : ℝ} (ep : 0<η) :
    ∃ J : ℕ, 0 < J ∧ ∀ (m N r : ℕ), 0 < N → r ≤ N →
      ∀ v : Fin m → ℝ, (∀ j, 0 ≤ v j) → Antitone v → (∑ j, v j) ≤ M →
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ J ∧
        ((2^j*N:ℕ):ℝ)*extendedTail v (2^j*N-r) ≤ η := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 0 (2*M/η))
  have jp : 0<J := by
    exact_mod_cast (show 0<(J:ℝ) from (le_max_left 0 (2*M/η)).trans_lt hJ)
  have tooMuch : M<(J:ℝ)*η/2 := by
    have hh := (div_lt_iff₀ ep).mp ((le_max_right 0 (2*M/η)).trans_lt hJ)
    linarith only [hh]
  refine ⟨J,jp,?_⟩
  intro m N r Np rN v vp ord mass
  let z := extendedTail v
  let edge (i : ℕ) := 2^i*N-r
  have z0 (i : ℕ) : 0≤z i := by
    dsimp only [z,extendedTail]
    split <;> first | exact vp _ | exact le_rfl
  have zd : Antitone z := extended_tail_antitone v vp ord
  have each (i : ℕ) : edge (i+1)=edge i+2^i*N := by
    have t : r≤2^i*N := rN.trans (Nat.le_mul_of_pos_left _ (by positivity))
    show 2^(i+1)*N-r=2^i*N-r+2^i*N
    rw [pow_succ,show (2^i*2)*N=2^i*N+2^i*N by ring]
    omega
  have pref (i : ℕ) : (∑j∈range (edge i),z j)≤M := by
    by_cases em : edge i≤m
    · have su := sum_le_sum_of_subset_of_nonneg (range_mono em) (fun j _ _ => z0 j)
      exact su.trans (by simpa only [z,extended_tail_total] using mass)
    · have eq : (∑j∈range (edge i),z j)=(∑j∈range m,z j) := by
        symm
        apply sum_subset (range_mono (le_of_not_ge em))
        intro j _ notMem
        exact (dif_neg (fun h => notMem (mem_range.mpr h)))
      rw [eq]
      simpa only [z,extended_tail_total] using mass
  by_contra! fail
  have large (i : ℕ) (hi : i+1≤J) :
      η/2 < ∑j∈range (2^i*N),z (edge i+j) := by
    have hh := fail (i+1) (by omega) hi
    change η < ((2^(i+1)*N:ℕ):ℝ)*z (edge (i+1)) at hh
    have part := sum_le_sum (s:=range (2^i*N)) (fun j hj =>
      zd (show edge i+j≤edge (i+1) by rw [each]; have h := mem_range.mp hj; omega))
    simp only [sum_const,card_range,nsmul_eq_mul] at part
    have e : ((2^(i+1)*N:ℕ):ℝ)=2*((2^i*N:ℕ):ℝ) := by push_cast; rw [pow_succ]; ring
    rw [e] at hh
    linarith only [hh,part]
  have accumulation (i : ℕ) : i≤J → (i:ℝ)*η/2≤∑j∈range (edge i),z j := by
    induction i with
    | zero =>
      intro _
      simp only [Nat.cast_zero,zero_mul,zero_div]
      exact sum_nonneg (fun j _ => z0 j)
    | succ i ih =>
      intro hi
      rw [each,sum_range_add,Nat.cast_succ]
      linarith only [ih (by omega),large i hi]
  exact (not_lt_of_ge ((accumulation J le_rfl).trans (pref J))) tooMuch

#print axioms dyadic_tail_overflow
end
end VolumePaper.MultiEnd
