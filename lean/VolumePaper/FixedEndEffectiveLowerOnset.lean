import VolumePaper.FixedEndEffectiveInverseLower
import VolumePaper.FixedEndInverseLimit
import VolumePaper.FixedEndDirectLimit

namespace VolumePaper.FixedEnd
open Finset Filter VolumePaper.Model
open scoped Topology

/-- q controls the reciprocal precision, and positive p/q is at least 1/q. -/
def effectiveWorkingSize (k q : ℕ) := 8*(k+2)*(q+1)

def effectiveDirectCutoff (k q : ℕ) : ℕ :=
  let M := effectiveWorkingSize k q
  bandRank k M (M+1)

def effectiveLowerOnset (k q : ℕ) : ℕ :=
  let R := effectiveDirectCutoff k q
  max (R+(R+1).choose 2+1) (effectiveInverseOnset k (effectiveWorkingSize k q))

/-- Both sides of the physical lower estimate use explicit, computable
integer rank and dimension bounds, for each positive rational tolerance p/q. -/
theorem effective_physical_lower_cutoffs {k p q : ℕ} (hk : 0<k) (hp : 0<p) (hq : 0<q)
    (n : ℕ) (hn : effectiveLowerOnset k q≤n) :
    let R := effectiveDirectCutoff k q
    let T := effectiveInverseCutoff k (effectiveWorkingSize k q)
    directInfimum k (Set.Iic R)-(p:ℝ)/q<C n k ∧
      inverseInfimum k (Set.Iic T)-(p:ℝ)/q<C n (n-k) := by
  let M := effectiveWorkingSize k q
  let R := effectiveDirectCutoff k q
  have size : 8*(k+1)≤M := by
    dsimp [M,effectiveWorkingSize]
    exact (by omega : 8*(k+1)≤8*(k+2)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have mpos : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have qpos : 0<(q:ℝ) := by exact_mod_cast hq
  have p1 : (1:ℝ)≤p := by exact_mod_cast hp
  have pd : 1/(q:ℝ)≤p/q := div_le_div_of_nonneg_right p1 qpos.le
  have num : (3+2*((k:ℝ)+1))*(q:ℝ)<M := by
    dsimp [M,effectiveWorkingSize]
    push_cast
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) qpos.le,Nat.cast_nonneg (α:=ℝ) k,qpos.le]
  have err : (3+2*((k:ℝ)+1))*(M:ℝ)⁻¹<(p:ℝ)/q := by
    rw [←div_eq_mul_inv]
    apply lt_of_lt_of_le _ pd
    exact (div_lt_div_iff₀ mpos qpos).mpr (by simpa using num)
  have inv : 6*(M:ℝ)⁻¹<(p:ℝ)/q := by
    apply lt_of_le_of_lt _ err
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr mpos.le)
    have k1 : (1:ℝ)≤k := by exact_mod_cast hk
    linarith
  have hh := max_le_iff.mp hn
  have direct := unrestricted_direct_lower hk size n hh.1
  have inverse := effective_inverse_lower hk (by omega : 4*(k+1)≤M) hh.2
  change directInfimum k (Set.Iic R)-_≤C n k at direct
  constructor
  · exact (sub_lt_sub_left err _).trans_le direct
  · exact (sub_lt_sub_left inv _).trans_le inverse

end VolumePaper.FixedEnd

