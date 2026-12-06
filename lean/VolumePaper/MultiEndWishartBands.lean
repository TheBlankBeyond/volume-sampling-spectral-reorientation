import VolumePaper.MultiEndWishartWindowAssembly

namespace VolumePaper.MultiEnd
open Finset Real
open scoped BigOperators

def bandPositions (r a b : ℕ) : Finset (Fin r) := univ.filter (fun k=>a ≤ k.val ∧ k.val<b)

@[simp] theorem mem_band_positions {r a b : ℕ} (k : Fin r) :
    k∈bandPositions r a b ↔ a ≤ k.val ∧ k.val<b := by simp [bandPositions]

theorem card_band_positions (r a b : ℕ) (br : b≤r) : (bandPositions r a b).card=b-a := by
  classical
  let e : Fin (b-a) ≃ (bandPositions r a b) :=
    { toFun := fun i=>⟨⟨a+i.val,by omega⟩,by rw [mem_band_positions]; change a≤a+i.val ∧ a+i.val<b; omega⟩
      invFun := fun k=>⟨k.val.val-a,by have p := (mem_band_positions k.val).mp k.property; omega⟩
      left_inv := fun i=>Fin.ext (by change a+i.val-a=i.val; omega)
      right_inv := fun k=>Subtype.ext (Fin.ext (by have p := (mem_band_positions k.val).mp k.property; change a+(k.val.val-a)=k.val.val; omega)) }
  simpa only [Fintype.card_coe,Fintype.card_fin] using (Fintype.card_congr e).symm

variable {β : Type*} [Fintype β]

noncomputable def intervalOwner {r : ℕ} (a b : β→ℕ) (k : Fin r) : Option β := by
  classical
  exact if e : ∃c,a c ≤ k.val ∧ k.val<b c then some e.choose else none

theorem interval_owner_iff {r : ℕ} (a b : β→ℕ) (dis : ∀c v,c≠v→b c≤a v ∨ b v≤a c)
    (k : Fin r) (c : β) :
    intervalOwner a b k=some c ↔ a c ≤ k.val ∧ k.val<b c := by
  classical
  unfold intervalOwner
  split_ifs with e
  · have spec := e.choose_spec
    constructor
    · intro eq
      exact (Option.some.inj eq) ▸ spec
    · intro hc
      congr 1
      by_contra ne
      rcases dis e.choose c ne with right|left <;> omega
  · simp only [reduceCtorEq,false_iff]
    exact fun h=>e ⟨c,h⟩

theorem interval_owner_sum {r : ℕ} (a b : β→ℕ) (dis : ∀c v,c≠v→b c≤a v ∨ b v≤a c)
    (br : ∀c,b c≤r) (f : β→ℝ) :
    (∑k : Fin r,(intervalOwner a b k).elim 0 f)=∑c,(b c-a c:ℕ)*(f c) := by
  classical
  have entry (k : Fin r) : (intervalOwner a b k).elim 0 f=∑c,if k∈bandPositions r (a c) (b c) then f c else 0 := by
    cases eq : intervalOwner a b k with
    | none =>
      have out (c : β) : k∉bandPositions r (a c) (b c) := by
        rw [mem_band_positions,←interval_owner_iff _ _ dis,eq]
        simp
      simp [out]
    | some c =>
      rw [sum_eq_single c]
      · simp [(mem_band_positions k).mpr ((interval_owner_iff _ _ dis _ _).mp eq)]
      · intro v _ ne
        rw [if_neg]
        intro mem
        exact ne (Option.some.inj (((interval_owner_iff _ _ dis _ _).mpr ((mem_band_positions k).mp mem)).symm.trans eq))
      · simp
  simp_rw [entry]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [←sum_filter]
  rw [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,card_band_positions r _ _ (br c)]

#print axioms interval_owner_sum
end VolumePaper.MultiEnd

