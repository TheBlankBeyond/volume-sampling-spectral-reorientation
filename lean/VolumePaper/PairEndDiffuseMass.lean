import VolumePaper.PairEndDiffuseSplit

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators

def diffuseTick (D K : ℕ) (g : Fin 3) (j : ℕ) :=
  diffusePrefix D K g (j+1)-diffusePrefix D K g j

private theorem abel (e u : ℕ → ℝ) (n : ℕ) :
    ∑j ∈ range n,(e (j+1)-e j)*u j=e n*u n-e 0*u 0+
      ∑j ∈ range n,e (j+1)*(u j-u (j+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,sum_range_succ,ih]; ring

private theorem drop_sum (u : ℕ → ℝ) (D : ℕ) : ∑j ∈ range D,(u j-u (j+1))=u 0-u D := by
  induction D with
  | zero => simp
  | succ D ih => rw [sum_range_succ,ih]; ring

/-- The selected eigenvalues in each group have the intended share of
the actual diffuse spectral mass, with a uniform absolute error. -/
theorem diffuse_group_mass {D K : ℕ} (hD : 0<D) (hK : 3*K≤D) (g : Fin 3)
    (u : ℕ → ℝ) (hu : Antitone u) :
    |(∑j ∈ range D,(diffuseTick D K g j:ℝ)*u j)-
      ((K:ℝ)/D)*(∑j ∈ range D,u j)| ≤ 2*(u 0-u D) := by
  let e (j : ℕ) : ℝ := (diffusePrefix D K g j:ℝ)-(j:ℝ)*K/D
  have h₀ : e 0=0 := by simp [e,diffuse_prefix_zero]
  have h₁ : e D=0 := by
    dsimp only [e]
    rw [diffuse_prefix_full hD]
    field_simp [show (D:ℝ)≠0 by exact_mod_cast hD.ne']
    ring
  have H : (∑j ∈ range D,(diffuseTick D K g j:ℝ)*u j)-((K:ℝ)/D)*(∑j ∈ range D,u j)=
      ∑j ∈ range D,(e (j+1)-e j)*u j := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    simp only [diffuseTick,e,Nat.cast_sub (diffuse_prefix_step hD hK g j).1,Nat.cast_add,Nat.cast_one]
    ring
  rw [H,abel,h₁,h₀]
  simp only [zero_mul,sub_zero,zero_add]
  calc
    _ ≤ ∑j ∈ range D,|e (j+1)*(u j-u (j+1))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑j ∈ range D,2*(u j-u (j+1)) := by
      apply sum_le_sum
      intro j _
      have hn := sub_nonneg.mpr (hu (show j≤j+1 by omega))
      rw [abs_mul,abs_of_nonneg hn]
      exact mul_le_mul_of_nonneg_right (diffuse_prefix_error hD K g (j+1)) hn
    _ = _ := by rw [←mul_sum,drop_sum]

def groupSlots (D K : ℕ) (g : Fin 3) : Finset (Fin D) :=
  univ.filter (fun j => diffuseTick D K g j=1)

theorem group_slots_card {D K : ℕ} (hD : 0<D) (hK : 3*K≤D) (g : Fin 3) :
    (groupSlots D K g).card=K := by
  have HH (n : ℕ) : ∑j ∈ range n,diffuseTick D K g j=diffusePrefix D K g n := by
    induction n with
    | zero => simp [diffuse_prefix_zero]
    | succ n ih =>
      rw [sum_range_succ,ih]
      have := (diffuse_prefix_step hD hK g n).1
      dsimp only [diffuseTick]
      omega
  have A := HH D
  rw [diffuse_prefix_full hD] at A
  apply Eq.trans _ A
  rw [groupSlots,card_filter,←Fin.sum_univ_eq_sum_range (fun j => diffuseTick D K g j)]
  apply sum_congr rfl
  intro j _
  have := diffuse_prefix_step hD hK g j
  dsimp only [diffuseTick]
  split <;> omega

theorem group_slots_disjoint {D K : ℕ} (hD : 0<D) (hK : 3*K≤D) {g k : Fin 3} (hne : g≠k) :
    Disjoint (groupSlots D K g) (groupSlots D K k) := by
  rw [Finset.disjoint_left]
  intro j hj hk
  have hlow := sum_le_sum_of_subset (s:=({g,k} : Finset (Fin 3))) (t:=univ)
    (f:=fun x => diffuseTick D K x j) (subset_univ _)
  simp only [groupSlots,mem_filter,mem_univ,true_and] at hj hk
  rw [sum_pair hne,hj,hk] at hlow
  change 1+1≤∑ x : Fin 3,diffuseTick D K x j at hlow
  have := diffuse_prefix_disjoint hD hK j
  change (∑ x : Fin 3,diffuseTick D K x j)≤1 at this
  omega

end VolumePaper.PairEnd
