import VolumePaper.PairEndDiffuseMass
import VolumePaper.PairEndPrimary
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Set

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators

def groupOrder {D K : ℕ} (hD : 0<D) (hK : 3*K≤D) (g : Fin 3) : Fin K ↪o Fin D :=
  (groupSlots D K g).orderEmbOfFin (group_slots_card hD hK g)

theorem group_order_mass {D K : ℕ} (hD : 0<D) (hK : 3*K≤D) (g : Fin 3)
    (u : ℕ → ℝ) (hu : Antitone u) :
    |(∑j : Fin K,u (groupOrder hD hK g j))-((K:ℝ)/D)*(∑j : Fin D,u j)|≤2*(u 0-u D) := by
  let J := groupSlots D K g
  let E := J.orderIsoOfFin (group_slots_card hD hK g)
  have h : ∑j : Fin K,u (groupOrder hD hK g j)=∑ j ∈ J,u j := by
    calc
      _ = ∑j : J,u j.val := E.toEquiv.sum_comp (fun j : J => u j.val)
      _ = _ := J.sum_coe_sort (fun j => u j)
  rw [h]
  have H := diffuse_group_mass hD hK g u hu
  rw [←Fin.sum_univ_eq_sum_range (fun j => (diffuseTick D K g j:ℝ)*u j),
      ←Fin.sum_univ_eq_sum_range u] at H
  convert H using 3
  rw [show J=univ.filter (fun j : Fin D => diffuseTick D K g j=1) from rfl,sum_filter]
  apply sum_congr rfl
  intro j _
  have hs := diffuse_prefix_step hD hK g j
  by_cases ht : diffuseTick D K g j=1
  · simp [ht]
  · have hz : diffuseTick D K g j=0 := by dsimp [diffuseTick] at ht ⊢; omega
    simp [hz]

def diffusePrimaryLabel {D K : ℕ} (hD : 0<D) (hK : 3*K≤D) (R : ℕ)
    (x : Cell K) : Fin (3+R+D) :=
  Fin.cases ⟨x.2.val,by have := x.2.isLt; omega⟩
    (fun j => ⟨3+R+(groupOrder hD hK x.2 j).val,by have := (groupOrder hD hK x.2 j).isLt; omega⟩) x.1

theorem diffuse_primary_injective {D K : ℕ} (hD : 0<D) (hK : 3*K≤D) (R : ℕ) :
    Function.Injective (diffusePrimaryLabel hD hK R) := by
  rintro ⟨x,g⟩ ⟨y,k⟩
  refine Fin.cases ?_ (fun i => ?_) x <;> refine Fin.cases ?_ (fun j => ?_) y
  · intro he
    have hh := congrArg (Fin.val (n:=3+R+D)) he
    exact Prod.ext rfl (Fin.ext hh)
  · intro he
    have h := congrArg Fin.val he
    change g.val=3+R+_ at h
    have := g.isLt
    omega
  · intro he
    have h := congrArg Fin.val he
    change 3+R+_=k.val at h
    have := k.isLt
    omega
  · intro he
    have hh := congrArg Fin.val he
    change 3+R+(groupOrder hD hK g i).val=3+R+(groupOrder hD hK k j).val at hh
    have eq : groupOrder hD hK g i=groupOrder hD hK k j := Fin.ext (by omega)
    have hm : groupOrder hD hK g i∈groupSlots D K g := orderEmbOfFin_mem .. 
    have hm' : groupOrder hD hK k j∈groupSlots D K k := orderEmbOfFin_mem ..
    have eg : g=k := by
      by_contra hh
      exact disjoint_left.mp (group_slots_disjoint hD hK hh) hm (eq ▸ hm')
    subst k
    exact Prod.ext (congrArg Fin.succ ((groupOrder hD hK g).injective eq)) rfl

/-- A single permutation assigns the true top three eigenvalues and every
selected diffuse eigenvalue to its prescribed primary column. All remaining
eigenvalues are available for a secondary orthogonal block. -/
theorem diffuse_primary_permutation {D K : ℕ} (hD : 0<D) (hK : 3*K≤D) (R : ℕ) :
    ∃ S : ℕ,∃ E : (Cell K ⊕ Fin S)≃Fin (3+R+D),
      3*(K+1)+S=3+R+D ∧ ∀x,E (.inl x)=diffusePrimaryLabel hD hK R x := by
  classical
  let f := diffusePrimaryLabel hD hK R
  let A := Set.range f
  let S := Fintype.card (Aᶜ : Set (Fin (3+R+D)))
  let L := Equiv.ofInjective f (diffuse_primary_injective hD hK R)
  let T := (Fintype.equivFin (Aᶜ : Set (Fin (3+R+D)))).symm
  let E : (Cell K ⊕ Fin S)≃Fin (3+R+D) := (Equiv.sumCongr L T).trans (Equiv.Set.sumCompl A)
  have hh := Fintype.card_congr E
  refine ⟨S,E,?_,fun _ => rfl⟩
  simpa [Cell,Nat.mul_comm] using hh

end VolumePaper.PairEnd
