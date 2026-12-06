import VolumePaper.MultiEndOriginalStrongCut

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

/-- The entire weak inverse spectrum outside the original strong cut has
bounded mass even when the number of physical axes grows much faster than m. -/
theorem original_weak_inverse_total {k m : ℕ} (kp : 0<k) (mp : 0<m)
    (v : Fin (k+m)→ℝ) (vp : ∀i,0<v i) (hs : Antitone v)
    (norm : elementary v (k+1)=elementary v k) {t : ℝ} (large : 1≤t)
    (tail : (∑j : Fin m,v (j.natAdd k))≤t) :
    (∑i∈(originalStrongSet v t)ᶜ,(v i)⁻¹)≤2*∑j : Fin m,v (j.natAdd k) := by
  classical
  let R := (univ : Finset (Fin k)).filter (fun i=>t<v (i.castAdd m))
  let e : Fin k ↪ Fin (k+m) := ⟨fun i=>i.castAdd m,fun _ _ h=>Fin.ext (congrArg (Fin.val (n:=k+m)) h)⟩
  have clause (i : Fin k⊕Fin m) :
      finSumFinEquiv i∈originalStrongSet v t ↔ v (finSumFinEquiv i)≤t := by
    simp [originalStrongSet]
  have seteq : (originalStrongSet v t)ᶜ=R.map e := by
    ext x
    obtain ⟨i,rfl⟩ := (@finSumFinEquiv k m).surjective x
    rw [mem_compl,clause]
    cases i with
    | inl i =>
      change ¬v (e i)≤t ↔ e i∈R.map e
      simp [R,e,not_le]
    | inr j =>
      have low := (single_le_sum (s:=univ) (fun a _=>(vp (a.natAdd k)).le) (mem_univ j)).trans tail
      change (¬v (j.natAdd k)≤t) ↔ _
      constructor
      · intro n; exact (n low).elim
      · intro mem _
        obtain ⟨a,_,eq⟩ := mem_map.mp mem
        have bad := congrArg Fin.val eq
        change a.val=k+j.val at bad
        have small := a.isLt
        omega
  rw [seteq,sum_map]
  have dec : Antitone (fun i : Fin k=>v (i.castAdd m)) := fun _ _ h=>hs h
  have h := (head_budget_consequences _ (fun i : Fin k=>vp (i.castAdd m)) dec).2.2 R
    (fun i hi=>large.trans (mem_filter.mp hi).2.le)
  exact h.trans (mul_le_mul_of_nonneg_left (normalized_mass_bounds kp mp v vp norm).2 (by norm_num))

#print axioms original_weak_inverse_total
end VolumePaper.MultiEnd
