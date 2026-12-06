import VolumePaper.PairEndHartleyBulk
import Mathlib.Tactic.FinCases

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators

/-- Counts selected positions of one group in a prefix of the decreasing
diffuse list. The three groups have exactly the same prescribed size. -/
def diffusePrefix (D K : ℕ) (g : Fin 3) (j : ℕ) := (j*(3*K)/D+g.val)/3

theorem diffuse_prefix_zero (D K : ℕ) (g : Fin 3) : diffusePrefix D K g 0=0 := by
  simp [diffusePrefix,Nat.div_eq_of_lt g.isLt]

theorem diffuse_prefix_full {D : ℕ} (hD : 0<D) (K : ℕ) (g : Fin 3) : diffusePrefix D K g D=K := by
  simp only [diffusePrefix,Nat.mul_div_cancel_left _ hD]
  have := g.isLt
  omega

theorem diffuse_prefix_total (D K j : ℕ) : ∑g : Fin 3,diffusePrefix D K g j=j*(3*K)/D := by
  simp only [Fin.sum_univ_three,diffusePrefix]
  change (j*(3*K)/D+0)/3+(j*(3*K)/D+1)/3+(j*(3*K)/D+2)/3=_
  omega

private theorem diffuse_slots {D K : ℕ} (hD : 0<D) (hK : 3*K≤D) (j : ℕ) :
    j*(3*K)/D≤(j+1)*(3*K)/D ∧ (j+1)*(3*K)/D≤j*(3*K)/D+1 := by
  constructor
  · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
  rw [←Nat.add_div_right _ hD]
  apply Nat.div_le_div_right
  rw [Nat.add_one_mul]
  omega

theorem diffuse_prefix_step {D K : ℕ} (hD : 0<D) (hK : 3*K≤D) (g : Fin 3) (j : ℕ) :
    diffusePrefix D K g j≤diffusePrefix D K g (j+1) ∧
      diffusePrefix D K g (j+1)≤diffusePrefix D K g j+1 := by
  have := diffuse_slots hD hK j
  dsimp [diffusePrefix]
  omega

theorem diffuse_prefix_disjoint {D K : ℕ} (hD : 0<D) (hK : 3*K≤D) (j : ℕ) :
    (∑ g : Fin 3,(diffusePrefix D K g (j+1)-diffusePrefix D K g j))≤1 := by
  have H := sum_tsub_distrib (s:=(univ : Finset (Fin 3)))
    (fun g _ => (diffuse_prefix_step hD hK g j).1)
  rw [H,diffuse_prefix_total,diffuse_prefix_total]
  have := diffuse_slots hD hK j
  omega

theorem diffuse_prefix_error {D : ℕ} (hD : 0<D) (K : ℕ) (g : Fin 3) (j : ℕ) :
    |(diffusePrefix D K g j:ℝ)-(j:ℝ)*K/D|≤2 := by
  let z := j*(3*K)/D
  have h₁ : z*D≤j*(3*K) := Nat.div_mul_le_self _ _
  have h₂ : j*(3*K)<(z+1)*D := (Nat.div_lt_iff_lt_mul hD).mp (by dsimp [z]; omega)
  have h₃ : 3*diffusePrefix D K g j≤z+2 ∧ z≤3*diffusePrefix D K g j+2 := by
    have := g.isLt
    dsimp [diffusePrefix,z]
    omega
  obtain ⟨h₃,h₄⟩ := h₃
  have A : (z:ℝ)*D≤(j:ℝ)*(3*K) := by exact_mod_cast h₁
  have B : (j:ℝ)*(3*K)<((z:ℝ)+1)*D := by exact_mod_cast h₂
  have C : (3:ℝ)*diffusePrefix D K g j≤z+2 := by exact_mod_cast h₃
  have E : (z:ℝ)≤3*diffusePrefix D K g j+2 := by exact_mod_cast h₄
  have HD : 0<(D:ℝ) := by exact_mod_cast hD
  obtain ⟨C',E'⟩ := And.intro (mul_le_mul_of_nonneg_right C HD.le) (mul_le_mul_of_nonneg_right E HD.le)
  apply abs_le.mpr
  constructor
  · have HH : (j:ℝ)*K/D≤(diffusePrefix D K g j:ℝ)+2 :=
      (div_le_iff₀ HD).mpr (by linarith only [B,E',HD])
    linarith only [HH]
  · have HH : (diffusePrefix D K g j:ℝ)-2≤(j:ℝ)*K/D :=
      (le_div_iff₀ HD).mpr (by linarith only [A,C',HD])
    linarith only [HH]

end VolumePaper.PairEnd
