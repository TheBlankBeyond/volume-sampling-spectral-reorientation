import VolumePaper.PairEndOccupancy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace VolumePaper.FixedEnd.PairLocal
open Finset
open scoped BigOperators
noncomputable section

def threeSize (a b c : ℕ) (g : Fin 3) : ℕ :=
  if g=0 then a else if g=1 then b else c

def threeOffset (a b : ℕ) (g : Fin 3) : ℕ :=
  if g=0 then 0 else if g=1 then a else a+b

private theorem three_partition_bound (a b c : ℕ) (g : Fin 3)
    (j : Fin (threeSize a b c g)) : threeOffset a b g+j.val<a+b+c := by
  have h := j.isLt
  fin_cases g <;> norm_num [threeSize,threeOffset] at h ⊢ <;> omega

def threeBlockMap (a b c : ℕ) (q : Σ g : Fin 3,Fin (threeSize a b c g)) : Fin (a+b+c) :=
  ⟨threeOffset a b q.1+q.2.val,three_partition_bound a b c q.1 q.2⟩

theorem three_block_bijective (a b c : ℕ) : Function.Bijective (threeBlockMap a b c) := by
  constructor
  · rintro ⟨g,i⟩ ⟨h,j⟩ e
    have v := congrArg Fin.val e
    change threeOffset a b g+i.val=threeOffset a b h+j.val at v
    have il := i.isLt
    have jl := j.isLt
    have gh : g=h := by
      fin_cases g <;> fin_cases h <;>
        norm_num [threeOffset,threeSize] at il jl v ⊢ <;> omega
    subst h
    have same : i=j := Fin.ext (by omega)
    subst j
    rfl
  · intro x
    by_cases a0 : x.val<a
    · refine ⟨⟨0,⟨x.val,by simpa [threeSize] using a0⟩⟩,Fin.ext ?_⟩
      simp [threeBlockMap,threeOffset]
    · by_cases b0 : x.val<a+b
      · have jlt : x.val-a<b := by omega
        refine ⟨⟨1,⟨x.val-a,by simpa [threeSize] using jlt⟩⟩,Fin.ext ?_⟩
        simp [threeBlockMap,threeOffset]
        omega
      · have hl := x.isLt
        have jlt : x.val-(a+b)<c := by omega
        refine ⟨⟨2,⟨x.val-(a+b),by simpa [threeSize] using jlt⟩⟩,Fin.ext ?_⟩
        simp [threeBlockMap,threeOffset]
        omega

def threeBlockEquiv (a b c : ℕ) : (Σ g : Fin 3,Fin (threeSize a b c g)) ≃ Fin (a+b+c) :=
  Equiv.ofBijective _ (three_block_bijective a b c)

theorem three_block_equiv_val (a b c : ℕ) (g : Fin 3) (j : Fin (threeSize a b c g)) :
    (threeBlockEquiv a b c ⟨g,j⟩).val=threeOffset a b g+j.val := rfl

def localInverseAxesMap (k : ℕ) (kp : 0<k) (flip : Bool)
    (q : Fin 3 ⊕ Fin (k-1)) : Fin (k+2) :=
  match q with
  | .inl g => ⟨if g=2 then k+1 else if flip then 1-g.val else g.val, by
      have h := g.isLt
      split_ifs <;> omega⟩
  | .inr j => ⟨j.val+2,by have h := j.isLt; omega⟩

private theorem axes_map_zero (k : ℕ) (kp : 0<k) (flip : Bool) :
    (localInverseAxesMap k kp flip (.inl 0)).val=(if flip then 1 else 0) := by
  cases flip <;> rfl

private theorem axes_map_one (k : ℕ) (kp : 0<k) (flip : Bool) :
    (localInverseAxesMap k kp flip (.inl 1)).val=(if flip then 0 else 1) := by
  cases flip <;> rfl

private theorem axes_map_two (k : ℕ) (kp : 0<k) (flip : Bool) :
    (localInverseAxesMap k kp flip (.inl 2)).val=k+1 := rfl

private theorem axes_map_mid (k : ℕ) (kp : 0<k) (flip : Bool) (i : Fin (k-1)) :
    (localInverseAxesMap k kp flip (.inr i)).val=i.val+2 := rfl

private theorem three_labels (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide

theorem local_inverse_axes_bijective (k : ℕ) (kp : 0<k) (flip : Bool) :
    Function.Bijective (localInverseAxesMap k kp flip) := by
  constructor
  · rintro (i|i) (j|j) e
    all_goals
      have h := congrArg Fin.val e
      have il := i.isLt
      have jl := j.isLt
    · congr 1
      rcases three_labels i with rfl|rfl|rfl <;> rcases three_labels j with rfl|rfl|rfl <;> cases flip <;>
        first | rfl | (norm_num [axes_map_zero,axes_map_one,axes_map_two] at h <;> omega)
    · exfalso
      rcases three_labels i with rfl|rfl|rfl <;> cases flip <;>
        norm_num [axes_map_zero,axes_map_one,axes_map_two,axes_map_mid] at h <;> omega
    · exfalso
      rcases three_labels j with rfl|rfl|rfl <;> cases flip <;>
        norm_num [axes_map_zero,axes_map_one,axes_map_two,axes_map_mid] at h <;> omega
    · congr 1
      apply Fin.ext
      change i.val+2=j.val+2 at h
      omega
  · intro x
    have hl := x.isLt
    by_cases a : x.val=0
    · refine ⟨.inl (if flip then 1 else 0),Fin.ext ?_⟩
      cases flip <;> simp [axes_map_zero,axes_map_one,a]
    by_cases b : x.val=1
    · refine ⟨.inl (if flip then 0 else 1),Fin.ext ?_⟩
      cases flip <;> simp [axes_map_zero,axes_map_one,b]
    by_cases c : x.val=k+1
    · exact ⟨.inl 2, Fin.ext (by simp [axes_map_two,c])⟩
    · exact ⟨.inr ⟨x.val-2,by omega⟩, Fin.ext (by change x.val-2+2=x.val; omega)⟩

def localInverseAxes (k : ℕ) (kp : 0<k) (flip : Bool) :
    Fin 3 ⊕ Fin (k-1) ≃ Fin (k+2) :=
  Equiv.ofBijective _ (local_inverse_axes_bijective k kp flip)

theorem local_inverse_axes_inr (k : ℕ) (kp : 0<k) (flip : Bool) (j : Fin (k-1)) :
    (localInverseAxes k kp flip (.inr j)).val=j.val+2 := rfl

theorem local_inverse_axes_zero (k : ℕ) (kp : 0<k) (flip : Bool) :
    (localInverseAxes k kp flip (.inl 0)).val=(if flip then 1 else 0) := by
  cases flip <;> rfl

theorem local_inverse_axes_one (k : ℕ) (kp : 0<k) (flip : Bool) :
    (localInverseAxes k kp flip (.inl 1)).val=(if flip then 0 else 1) := by
  cases flip <;> rfl

theorem local_inverse_axes_two (k : ℕ) (kp : 0<k) (flip : Bool) :
    (localInverseAxes k kp flip (.inl 2)).val=k+1 := rfl

end
end VolumePaper.FixedEnd.PairLocal
