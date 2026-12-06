import VolumePaper.PlanarSpikeEnd
import Mathlib.Algebra.Order.Floor.Semiring

namespace VolumePaper.PlanarSpikeEnd
open Finset
open scoped BigOperators

/-- Exact unbiased rounding of three planar design counts. The random
part is one labelled atom or the negative of one labelled atom. -/
theorem planar_unbiased_counts (k : ℕ) (p : Fin 3 → ℝ)
    (hp : ∀ i,0≤p i) (hs : ∑ i,p i=1) :
    (∃ c : Fin 3 → ℕ, (∑ i,c i)=k ∧ ∀ i,(c i:ℝ)=(k:ℝ)*p i)
    ∨ ∃ (w : Fin 3 → ℝ) (count : Fin 3 → Fin 3 → ℕ) (sign : ℝ),
      sign^2=1 ∧ (∀ i,0≤w i) ∧ (∑ i,w i)=1 ∧
      (∀ j,(∑ i,count j i)=k) ∧
      ∀ i j,(count j i:ℝ)=(k:ℝ)*p i+sign*((if i=j then 1 else 0)-w i) := by
  let t (i : Fin 3) : ℝ := (k:ℝ)*p i
  let b (i : Fin 3) := ⌊t i⌋₊
  let f (i : Fin 3) := t i-(b i:ℝ)
  let B := ∑ i,b i
  let R := k-B
  have t0 i : 0≤t i := mul_nonneg (Nat.cast_nonneg k) (hp i)
  have ts : ∑ i,t i=(k:ℝ) := by simp [t,←mul_sum,hs]
  have flo i : (b i:ℝ)≤t i := Nat.floor_le (t0 i)
  have f0 i : 0≤f i := sub_nonneg.mpr (flo i)
  have f1 i : f i<1 := by
    have e := Nat.lt_floor_add_one (t i)
    change t i < (b i:ℝ)+1 at e
    dsimp [f]
    linarith
  have hb : B≤k := by
    have h : (B:ℝ)≤(k:ℝ) := by
      rw [←ts]
      simpa [B] using sum_le_sum (fun i (_ : i∈univ) => flo i)
    exact_mod_cast h
  have sumF : ∑ i,f i=(R:ℝ) := by
    rw [show (∑ i,f i)=(∑ i,t i)-(B:ℝ) by simp [f,B,sum_sub_distrib],
      ts,show (R:ℝ)=(k:ℝ)-(B:ℝ) by exact Nat.cast_sub hb]
  have Rlt : R<3 := by
    have h := sum_lt_sum_of_nonempty (s:=univ) (⟨(0:Fin 3),mem_univ _⟩)
      (fun i _ => f1 i)
    rw [sumF] at h
    exact_mod_cast (show (R:ℝ)<3 by simpa using h)
  rcases (show R=0 ∨ R=1 ∨ R=2 by omega) with h | h | h
  · left
    have z : ∑ i,f i=0 := by rw [sumF,h,Nat.cast_zero]
    have fz := (sum_eq_zero_iff_of_nonneg (fun i _ => f0 i)).mp z
    refine ⟨b,by dsimp [B,R] at h hb ⊢; omega,fun i => ?_⟩
    have H := fz i (mem_univ i)
    change t i-(b i:ℝ)=0 at H
    linarith
  · right
    let count (j i : Fin 3) := b i+if i=j then 1 else 0
    refine ⟨f,count,1,by norm_num,f0,by simpa [h] using sumF,?_,?_⟩
    · intro j
      change (∑ i, (b i + (if i=j then 1 else 0)))=k
      rw [sum_add_distrib]
      change B+(∑ i : Fin 3, if i=j then 1 else 0)=k
      simp only [sum_ite_eq',mem_univ,if_true]
      dsimp [R] at h
      omega
    · intro i j
      change ((b i+if i=j then 1 else 0:ℕ):ℝ) =
        t i+1*((if i=j then 1 else 0)-f i)
      by_cases e : i=j <;> simp [e,f] <;> ring
  · right
    let w (i : Fin 3) := 1-f i
    let count (j i : Fin 3) := b i+if i=j then 0 else 1
    have hw : ∑ i,w i=1 := by
      norm_num [w,sum_sub_distrib,sumF,h]
    refine ⟨w,count,-1,by norm_num,fun i => sub_nonneg.mpr (f1 i).le,hw,?_,?_⟩
    · intro j
      change (∑ i, (b i + (if i=j then 0 else 1)))=k
      rw [sum_add_distrib]
      have e : (∑ i : Fin 3, if i=j then (0:ℕ) else 1)=2 := by
        have hSum : (∑ i : Fin 3, ((if i=j then (0:ℕ) else 1)+(if i=j then 1 else 0))) =
            ∑ _i : Fin 3, (1:ℕ) := by
          apply sum_congr rfl
          intro i _
          split_ifs <;> simp
        rw [sum_add_distrib] at hSum
        simp only [sum_ite_eq',mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,
          nsmul_eq_mul,mul_one] at hSum
        omega
      rw [e]
      change B+2=k
      dsimp [R] at h
      omega
    · intro i j
      change ((b i+if i=j then 0 else 1:ℕ):ℝ) =
        t i+(-1)*((if i=j then 1 else 0)-w i)
      by_cases e : i=j <;> simp [e,w,f] <;> ring

#print axioms planar_unbiased_counts
end VolumePaper.PlanarSpikeEnd
