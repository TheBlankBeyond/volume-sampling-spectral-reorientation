import VolumePaper.MultiEndHeadBudget

namespace VolumePaper.MultiEnd
open Finset
open scoped BigOperators

/-- Every weak head lies in the final segment whose length is the actual
weak-head count. This also covers ties at the unit threshold. -/
theorem strong_before_weak_suffix {k : ℕ} (v : Fin k → ℝ) (hs : Antitone v) (x : Fin k)
    (before : x.val<k-(univ.filter (fun i => v i<1)).card) : 1≤v x := by
  classical
  by_contra! weak
  let D := univ.filter (fun i => v i<1)
  let e : Fin (k-x.val) ↪ Fin k := ⟨fun j => ⟨x.val+j.val,by have := j.isLt; have := x.isLt; omega⟩,
    fun i j eq => Fin.ext (by have := congrArg Fin.val eq; dsimp at this; omega)⟩
  have inc : univ.map e ⊆ D := by
    rintro i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(hs (show x≤e j by change x.val≤x.val+j.val; omega)).trans_lt weak⟩
  have lower := card_le_card inc
  simp only [card_map,card_univ,Fintype.card_fin] at lower
  change x.val<k-D.card at before
  omega

/-- A uniform reciprocal budget protects every active prefix ending at or
before the median and the entire intermediate harmonic reserve. The chosen
constants are independent of the two physical dimensions. -/
theorem protected_head_thresholds {k r : ℕ} (hr : 0<r) (hrk : 2*r≤k)
    (v : Fin k → ℝ) (hv : ∀i,0<v i) (hs : Antitone v)
    {M : ℝ} (hM : 0<M) (budget : (∑i,1/(1+v i))≤M) (big : 8*M<(k:ℝ)) :
    let l := (univ.filter (fun i => v i<1)).card
    let p := k-r-l
    let V := ∑i : Fin p,(v ⟨r+i.val,by have := i.isLt; dsimp only [p] at *; omega⟩)⁻¹
    (l:ℝ)≤2*M ∧ r+l≤k ∧ (k:ℝ)/(4*M)≤v ⟨r-1,by omega⟩ ∧
      0<p ∧ V≤2*M ∧ (k:ℝ)/(8*M)≤(p:ℝ)/V := by
  classical
  let l := (univ.filter (fun i => v i<1)).card
  let p := k-r-l
  let R (i : Fin p) : Fin k := ⟨r+i.val,by have := i.isLt; dsimp [p] at *; omega⟩
  let V := ∑i : Fin p,(v (R i))⁻¹
  obtain ⟨count,quant,subset⟩ := head_budget_consequences v hv hs
  have ll : (l:ℝ)≤2*M := count.trans (by linarith only [budget])
  have rR : 2*(r:ℝ)≤k := by exact_mod_cast hrk
  have lsmall : 4*(l:ℝ)<k := by linarith
  have ls : 4*l<k := by exact_mod_cast lsmall
  have rl : r+l≤k := by omega
  have pp : 0<p := by dsimp [p]; omega
  let j : Fin k := ⟨r-1,by omega⟩
  have nk : k≤2*(k-j.val) := by dsimp [j]; omega
  have re := (quant j).trans (mul_le_mul_of_nonneg_right budget (by have := hv j; positivity))
  have head : (k:ℝ)/(4*M) ≤ v j := by
    have nk' : (k:ℝ)≤2*((k-j.val:ℕ):ℝ) := by exact_mod_cast nk
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [nk',re,big]
  have inj : Function.Injective R := fun i j e => Fin.ext (by
    have z := congrArg Fin.val e
    dsimp [R] at z
    omega)
  let E : Fin p ↪ Fin k := ⟨R,inj⟩
  let A := univ.map E
  have res : V≤2*M := by
    have strong : ∀i∈A,1≤v i := by
      rintro i hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      apply strong_before_weak_suffix v hs
      change r+j.val<k-l
      have := j.isLt
      dsimp [p] at *
      omega
    have e := subset A strong
    dsimp only [A] at e
    rw [sum_map] at e
    exact e.trans (by linarith only [budget])
  have tot : k≤4*p := by dsimp [p]; omega
  have vr : 0<V := sum_pos (fun i _ => inv_pos.mpr (hv _)) ⟨⟨0,pp⟩,mem_univ _⟩
  refine ⟨ll,rl,head,pp,res,?_⟩
  change (k:ℝ)/(8*M)≤(p:ℝ)/V
  apply (div_le_div_iff₀ (by positivity) vr).mpr
  have tot' : (k:ℝ)≤4*(p:ℝ) := by exact_mod_cast tot
  have e1 := mul_le_mul_of_nonneg_left res (Nat.cast_nonneg k)
  have e2 := mul_le_mul_of_nonneg_right tot' (by positivity : 0≤2*M)
  nlinarith only [e1,e2]

#print axioms strong_before_weak_suffix
#print axioms protected_head_thresholds
end VolumePaper.MultiEnd

