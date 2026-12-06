import VolumePaper.MultiEndQuantile

namespace VolumePaper.MultiEnd
open Finset
open scoped BigOperators

/-- Quantile form of M5, uniform in the prefix length. -/
theorem uniform_tail_quantile_constant {D : ℝ} (hD : 0<D) {a b t V M u : ℝ} (ha : 0<a) (hb : 0<b) (ht : 1≤t)
    (hu : 0≤u) (hm : V≤M) (large : (2*D)*a*M ≤ Real.sqrt b)
    (prefixBound : u*(Real.sqrt (b*t)/(D*a)-V) ≤ 2*V+1) :
    u ≤ (2*D)*a*(2*M+1)/Real.sqrt (b*t) := by
  have hp : 0<Real.sqrt (b*t) := Real.sqrt_pos.mpr (mul_pos hb (by linarith))
  have bnd : Real.sqrt b ≤ Real.sqrt (b*t) := Real.sqrt_le_sqrt (by nlinarith only [hb,ht])
  have vm := (mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ)≤(2*D)*a)).trans (large.trans bnd)
  have coef : Real.sqrt (b*t)/((2*D)*a) ≤ Real.sqrt (b*t)/(D*a)-V := by
    field_simp
    nlinarith only [vm]
  have ub := (mul_le_mul_of_nonneg_left coef hu).trans prefixBound
  apply (le_div_iff₀ hp).mpr
  have ub' : u*Real.sqrt (b*t) / ((2*D)*a) ≤ 2*V+1 := by simpa only [mul_div_assoc] using ub
  have hh := (div_le_iff₀ (by positivity : 0<(2*D)*a)).mp ub'
  nlinarith only [hh,mul_le_mul_of_nonneg_left hm (by positivity : 0≤(4*D)*a)]

theorem uniform_tail_quantile {a b t V M u : ℝ} (ha : 0<a) (hb : 0<b) (ht : 1≤t)
    (hu : 0≤u) (hm : V≤M) (large : 4000*a*M ≤ Real.sqrt b)
    (prefixBound : u*(Real.sqrt (b*t)/(2000*a)-V) ≤ 2*V+1) :
    u ≤ 4000*a*(2*M+1)/Real.sqrt (b*t) :=
  by
    have e : (2:ℝ)*2000=4000 := by norm_num
    simpa only [e] using uniform_tail_quantile_constant (by norm_num : (0:ℝ)<2000)
      ha hb ht hu hm (by rwa [e]) prefixBound

/-- Reciprocal head budget controls the number of weak heads, a whole
head quantile, and the inverse sum on any reserve containing strong heads. -/
theorem head_budget_consequences {k : ℕ} (v : Fin k → ℝ) (hv : ∀i,0<v i) (hs : Antitone v) :
    let V := ∑i,1/(1+v i)
    ((univ.filter (fun i => v i<1)).card:ℝ) ≤ 2*V ∧
    (∀ j : Fin k, ((k-j.val:ℕ):ℝ) ≤ V*(1+v j)) ∧
    (∀ R : Finset (Fin k),(∀i∈R,1≤v i) → ∑i∈R,(v i)⁻¹≤2*V) := by
  classical
  let V := ∑i,1/(1+v i)
  have nonneg i : 0≤1/(1+v i) := by have := hv i; positivity
  have restricted (R : Finset (Fin k)) : ∑i∈R,1/(1+v i)≤V :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nonneg i)
  refine ⟨?_,?_,?_⟩
  · let R := univ.filter (fun i => v i<1)
    have low : ∑i∈R,(1:ℝ) ≤ ∑i∈R,2*(1/(1+v i)) := by
      apply sum_le_sum
      intro i hi
      have h := (mem_filter.mp hi).2
      change v i < 1 at h
      have p : 0<1+v i := by have := hv i; positivity
      rw [←mul_div_assoc,le_div_iff₀ p]
      linarith
    rw [←mul_sum] at low
    simpa [R,V] using low.trans (mul_le_mul_of_nonneg_left (restricted R) (by norm_num))
  · intro j
    let e : Fin (k-j.val) ↪ Fin k := ⟨fun i => ⟨j.val+i.val,by have := j.isLt; have := i.isLt; omega⟩,
      fun i i' eq => Fin.ext (by have := congrArg Fin.val eq; dsimp at this; omega)⟩
    have lower i : 1/(1+v j) ≤ 1/(1+v (e i)) := by
      apply one_div_le_one_div_of_le (by have := hv (e i); positivity)
      have before : j≤e i := by change j.val≤j.val+i.val; omega
      exact add_le_add_right (hs before) _
    have low := sum_le_sum (s:=univ) (fun i _ => lower i)
    have trim := restricted (univ.map e)
    rw [sum_map] at trim
    have bound := low.trans trim
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_div_assoc,mul_one] at bound
    exact (div_le_iff₀ (by have := hv j; positivity)).mp bound
  · intro R strong
    have low : ∑i∈R,(v i)⁻¹≤∑i∈R,2*(1/(1+v i)) := by
      apply sum_le_sum
      intro i hi
      have s := strong i hi
      have p := hv i
      rw [←one_div,←mul_div_assoc]
      apply (div_le_div_iff₀ p (by positivity)).mpr
      linarith
    rw [←mul_sum] at low
    exact low.trans (mul_le_mul_of_nonneg_left (restricted R) (by norm_num))

#print axioms uniform_tail_quantile
#print axioms head_budget_consequences
end VolumePaper.MultiEnd
