import VolumePaper.MultiEndRankMonotone
import VolumePaper.MultiEndWitness

namespace VolumePaper.MultiEnd
open VolumePaper.Model VolumePaper.Design VolumePaper.ExpansionMultilevel
open scoped BigOperators

/-- A spectrum may provide a rank smaller than the requested count, by a
fixed factor. Under a common comparison constant this still covers every
large rank, using the actual monotonicity of the design supremum. -/
theorem uniform_rank_transfer {a M C : ℝ} (ha : 0<a) (hM : 0<M) (hC : 0<C)
    (k₀ : ℕ) (family : ∀ k≥k₀,∃ b : ℕ,b≤k ∧ (k:ℝ)≤M*b ∧
      beta ⌊a*b⌋₊ ≤ C*Real.sqrt b) :
    ∃ A : ℝ,0<A ∧ ∃ d₀ : ℕ,∀d≥d₀,beta d≤A*Real.sqrt d := by
  obtain ⟨T,ht⟩ := exists_nat_gt (max 1 (M/a))
  have tp : 1≤T := by exact_mod_cast (show (1:ℝ)≤T from (le_max_left _ _).trans ht.le)
  have tp' : 0<(T:ℝ) := by exact_mod_cast (by omega : 0<T)
  have mT : M≤a*T := by
    have eq := (div_le_iff₀ ha).mp ((le_max_right _ _).trans ht.le)
    linarith
  refine ⟨C*Real.sqrt T,by positivity,k₀,?_⟩
  intro d hd
  have big : k₀≤T*d := hd.trans (by simpa using Nat.mul_le_mul_right d tp)
  obtain ⟨b,bl,bu,hb⟩ := family (T*d) big
  push_cast at bu
  have low : (d:ℝ)≤a*b := by
    have e1 := mul_le_mul_of_nonneg_right mT (Nat.cast_nonneg d)
    have e2 := mul_le_mul_of_nonneg_left bu ha.le
    apply le_of_mul_le_mul_left (a:=M) _ hM
    nlinarith only [e1,e2]
  have step := (design_rank_monotone (Nat.le_floor low)).trans hb
  apply step.trans
  have up := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (show (b:ℝ)≤(T*d:ℕ) by exact_mod_cast bl)) hC.le
  simpa only [Nat.cast_mul,Real.sqrt_mul tp'.le,mul_assoc] using up

/-- The two reverse implications of the order corollary from their
separately stated numbered prerequisites: the actual positive-spectrum
floor and the actual multilevel converse. -/
theorem positive_witness_reverse_constant {D : ℝ} (hD : 0<D)
    (floor : ∀ {n k : ℕ},0<k → k<n → ∀v : Fin n → ℝ,(∀i,0<v i) →
      1/(D*Real.sqrt (min k (n-k):ℕ)) ≤ rho v k)
    (converse : ∀a : ℝ,0<a → ∃ c C : ℝ,0<c ∧ 0<C ∧ ∃ b₀ : ℕ,
      ∀{n k : ℕ},k<n → b₀≤min k (n-k) → ∀v : Fin n → ℝ,(∀i,0<v i) →
      Real.sqrt (min k (n-k):ℕ)*rho v k≤a →
      beta ⌊c*(min k (n-k):ℕ)⌋₊ ≤ C*Real.sqrt (min k (n-k):ℕ)) :
    ((∃ A : ℝ,0<A ∧ ∃d₀ : ℕ,∀d≥d₀,∃n k,k<n ∧ min k (n-k)=d ∧
      ∃v : Fin n → ℝ,(∀i,0<v i) ∧ rho v k≤A/Real.sqrt d) ∨
     (∃ A : ℝ,0<A ∧ ∃ k₀ : ℕ,∀k≥k₀,dimensionInfimum k≤A/Real.sqrt k)) →
    ∃ C : ℝ,0<C ∧ ∃d₀ : ℕ,∀d≥d₀,beta d≤C*Real.sqrt d := by
  rintro (⟨a,ha,d₀,fam⟩|dim)
  · obtain ⟨c,C,hc,hC,d₁,conv⟩ := converse a ha
    apply uniform_rank_transfer (M:=1) hc zero_lt_one hC (max 1 (max d₀ d₁))
    intro d hd
    obtain ⟨n,k,hkn,e,v,hv,h⟩ := fam d (by omega)
    have dpos : 0<(d:ℝ) := by exact_mod_cast (by omega : 0<d)
    have hp := Real.sqrt_pos.mpr dpos
    have bound := conv hkn (by omega) v hv (by rw [e,mul_comm]; exact (le_div_iff₀ hp).mp h)
    exact ⟨d,le_rfl,by simp,by simpa [e] using bound⟩
  · obtain ⟨a,ha,k₀,fam⟩ := dimension_growth_iff_positive_witness.mp dim
    obtain ⟨c,C,hc,hC,b₀,conv⟩ := converse a ha
    let M := (D*a)^2
    have hM : 0<M := by dsimp [M]; positivity
    obtain ⟨k₁,large⟩ := exists_nat_gt (M*b₀)
    apply uniform_rank_transfer hc hM hC (max 1 (max k₀ k₁))
    intro k hk
    have hp : 0<k := by omega
    obtain ⟨n,hkn,v,hv,h⟩ := fam k (by omega)
    let b := min k (n-k)
    have bp : 0<b := by dsimp [b]; omega
    have kp : 0<Real.sqrt (k:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hp)
    have bs : 0<Real.sqrt (b:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast bp)
    have fl := (floor hp hkn v hv).trans h
    have base : Real.sqrt k ≤ (D*a)*Real.sqrt b := by
      have d := (div_le_div_iff₀ (by positivity : 0<D*Real.sqrt (b:ℝ)) kp).mp fl
      nlinarith only [d]
    have km : (k:ℝ)≤M*b := by
      have sq := pow_le_pow_left₀ kp.le base 2
      rwa [Real.sq_sqrt (Nat.cast_nonneg k),mul_pow,Real.sq_sqrt (Nat.cast_nonneg b)] at sq
    have big : b₀≤b := by
      have top : M*b₀≤k := large.le.trans (by exact_mod_cast (show k₁≤k by omega))
      exact_mod_cast (le_of_mul_le_mul_left (top.trans km) hM)
    have bk : b≤k := min_le_left _ _
    have H := conv hkn big v hv (by
      have h' := (le_div_iff₀ kp).mp h
      have small := Real.sqrt_le_sqrt (show (b:ℝ)≤k by exact_mod_cast bk)
      have rz := div_nonneg (universal_x_nonnegative hkn.le v hv) (universal_y_positive hkn v hv).le
      exact (mul_le_mul_of_nonneg_right small rz).trans (by simpa [mul_comm] using h'))
    exact ⟨b,bk,km,H⟩

theorem positive_witness_reverse
    (floor : ∀ {n k : ℕ},0<k → k<n → ∀v : Fin n → ℝ,(∀i,0<v i) →
      1/(2000*Real.sqrt (min k (n-k):ℕ)) ≤ rho v k)
    (converse : ∀a : ℝ,0<a → ∃ c C : ℝ,0<c ∧ 0<C ∧ ∃ b₀ : ℕ,
      ∀{n k : ℕ},k<n → b₀≤min k (n-k) → ∀v : Fin n → ℝ,(∀i,0<v i) →
      Real.sqrt (min k (n-k):ℕ)*rho v k≤a →
      beta ⌊c*(min k (n-k):ℕ)⌋₊ ≤ C*Real.sqrt (min k (n-k):ℕ)) :
    ((∃ A : ℝ,0<A ∧ ∃d₀ : ℕ,∀d≥d₀,∃n k,k<n ∧ min k (n-k)=d ∧
      ∃v : Fin n → ℝ,(∀i,0<v i) ∧ rho v k≤A/Real.sqrt d) ∨
     (∃ A : ℝ,0<A ∧ ∃ k₀ : ℕ,∀k≥k₀,dimensionInfimum k≤A/Real.sqrt k)) →
    ∃ C : ℝ,0<C ∧ ∃d₀ : ℕ,∀d≥d₀,beta d≤C*Real.sqrt d :=
  positive_witness_reverse_constant (by norm_num : (0:ℝ)<2000) floor converse

#print axioms uniform_rank_transfer
#print axioms positive_witness_reverse
end VolumePaper.MultiEnd
