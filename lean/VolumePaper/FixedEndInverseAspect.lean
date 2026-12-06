import VolumePaper.FixedEndInverseDyadicSize

namespace VolumePaper.FixedEnd
open Filter Finset VolumePaper.Model
noncomputable section

theorem inverse_dyadic_aspect_eventually (M H b r : ℕ) (m4 : 4≤M) (hm : M≤H)
    (rb : r≤b) (δ η : ℝ) (δp : 0<δ) (ηp : 0<η) :
    ∀ᶠ n : ℕ in atTop, ∃ a h N A c : ℕ,
      H≤h ∧ h<2*H ∧ N=h*2^a ∧ N+A=n ∧ b≤c ∧ c≤n ∧ b<n ∧
      N=r+(c-b) ∧ A=(b-r)+(n-c) ∧ 0<N ∧ 0<A ∧ r≤N ∧
      (2*(M:ℝ))⁻¹*(n:ℝ)≤A ∧
      1-2/(M:ℝ)≤(N:ℝ)/(n:ℝ) ∧ (N:ℝ)/(n:ℝ)≤1 ∧
      (b:ℝ)≤δ/2*((n-b:ℕ):ℝ) ∧
      (h:ℝ)/(((N-h:ℕ):ℝ)+1)≤η := by
  have m2 : 2≤M := by omega
  have mpos : 0<M := by omega
  obtain ⟨t,ht⟩ := exists_nat_gt (2*(b:ℝ)/δ)
  obtain ⟨U,hU⟩ := exists_nat_gt ((2*(H:ℝ))/η)
  let n0 := 4*(U+b+H+M*(b+1)+t+1)
  filter_upwards [eventually_ge_atTop n0] with n nn
  have Hn : 4*H≤n := by dsimp [n0] at nn; omega
  have Bn : n/M≥b-r := by
    apply (Nat.le_div_iff_mul_le mpos).mpr
    have z := Nat.mul_le_mul_left M (show b-r≤b+1 by omega)
    rw [mul_comm (b-r) M]
    dsimp [n0] at nn
    omega
  obtain ⟨a,h,N,A,bin,sz,sum,Np,Ap,low,high⟩ := inverse_dyadic_active_size m2 hm Hn
  have ml : (n/M:ℕ)≤A := low
  have nmp : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have Aeq : A=n-N := by omega
  let c := (N-r)+b
  have hleft := (mem_Ico.mp bin).1
  have hright := (mem_Ico.mp bin).2
  have Nhalf : n≤2*N := by
    have h4 : 4≤H := by omega
    have a : 4*(n/M)≤n := by
      exact (Nat.mul_le_mul_right _ m4).trans (by simpa [mul_comm] using Nat.div_mul_le_self n M)
    have b : 4*(n/H)≤n := by
      exact (Nat.mul_le_mul_right _ h4).trans (by simpa [mul_comm] using Nat.div_mul_le_self n H)
    omega
  have RN : r≤N := by dsimp [n0] at nn; omega
  have Cn : c≤n := by
    dsimp [c]
    omega
  have nc : 0≤(n:ℝ) := np.le
  have nd : (n/M:ℕ)≤n := Nat.div_le_self _ _
  have lm : (n:ℝ)/(2*(M:ℝ))≤(n/M:ℕ) := by
    have nm : 2*M≤n := by dsimp [n0] at nn; omega
    have loss := Nat.mod_lt n (show 0<M by omega)
    have exact := Nat.mod_add_div n M
    have mcast : (n:ℝ)≤(M:ℝ)*((n/M:ℕ):ℝ)+(M:ℝ) := by
      have ee : n≤M*(n/M)+M := by omega
      exact_mod_cast ee
    have m1 : 1≤((n/M:ℕ):ℝ) := by
      have a : 1≤n/M := Nat.div_pos (by omega) mpos
      exact_mod_cast a
    apply (div_le_iff₀ (by positivity : 0<2*(M:ℝ))).mpr
    nlinarith only [mcast,mul_le_mul_of_nonneg_left m1 nmp.le]
  have sup : (A:ℝ)≤(n:ℝ)/(M:ℝ)+(n:ℝ)/(H:ℝ) := by
    have nm : ((n/M:ℕ):ℝ)≤(n:ℝ)/(M:ℝ) := by
      exact (le_div_iff₀ nmp).mpr (by exact_mod_cast Nat.div_mul_le_self n M)
    have nhp : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
    have nh : ((n/H:ℕ):ℝ)≤(n:ℝ)/(H:ℝ) := by
      exact (le_div_iff₀ nhp).mpr (by exact_mod_cast Nat.div_mul_le_self n H)
    have cast : (A:ℝ)≤((n/M:ℕ):ℝ)+((n/H:ℕ):ℝ) := by exact_mod_cast high
    linarith only [cast,nm,nh]
  have hi : (A:ℝ)≤2*((n:ℝ)/(M:ℝ)) := by
    have c : (n:ℝ)/(H:ℝ)≤(n:ℝ)/(M:ℝ) :=
      div_le_div_of_nonneg_left nc nmp (by exact_mod_cast hm)
    linarith only [sup,c]
  have nsum : (N:ℝ)+(A:ℝ)=n := by exact_mod_cast sum
  have Rlow : 1-2/(M:ℝ)≤(N:ℝ)/(n:ℝ) := by
    apply (le_div_iff₀ np).mpr
    calc
      _ = (n:ℝ)-2*((n:ℝ)/(M:ℝ)) := by ring
      _ ≤ _ := by linarith only [hi,nsum]
  have Bsmall : (b:ℝ)≤δ/2*((n-b:ℕ):ℝ) := by
    have td : (t:ℝ)≤((n-b:ℕ):ℝ) := by
      exact_mod_cast (show t≤n-b by dsimp [n0] at nn; omega)
    have tt := (div_lt_iff₀ δp).mp (ht.trans_le td)
    linarith only [tt]
  have ηsmall : (h:ℝ)/(((N-h:ℕ):ℝ)+1)≤η := by
    have e : ((U:ℕ):ℝ)≤((N-h:ℕ):ℝ)+1 := by
      have z : U≤N-h := by dsimp [n0] at nn; omega
      exact (by exact_mod_cast z : (U:ℝ)≤((N-h:ℕ):ℝ)).trans (le_add_of_nonneg_right zero_le_one)
    have d : 0<((N-h:ℕ):ℝ)+1 := by positivity
    have t := (div_lt_iff₀ ηp).mp (hU.trans_le e)
    apply (div_le_iff₀ d).mpr
    have c : (h:ℝ)≤2*(H:ℝ) := by exact_mod_cast hright.le
    linarith only [t,c]
  exact ⟨a,h,N,A,c,hleft,hright,sz,sum,by dsimp [c]; omega,Cn,
    by dsimp [n0] at nn; omega,by dsimp [c]; omega,by dsimp [c]; omega,
    Np,Ap,RN,by rw [mul_comm,←div_eq_mul_inv]; exact lm.trans (by exact_mod_cast low),
    Rlow,(div_le_iff₀ np).mpr (by simpa using (show (N:ℝ)≤n by exact_mod_cast (show N≤n by omega))),
    Bsmall,ηsmall⟩

end
end VolumePaper.FixedEnd
