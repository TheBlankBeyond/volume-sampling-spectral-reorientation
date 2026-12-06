import VolumePaper.MultiEndStrongInverseCut
import VolumePaper.MultiEndLocalization

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

noncomputable def originalStrongSet {k m : ℕ} (v : Fin (k+m)→ℝ) (t : ℝ) : Finset (Fin (k+m)) :=
  ((univ : Finset (Fin k⊕Fin m)).filter (fun i=>v (finSumFinEquiv i)≤t)).map finSumFinEquiv.toEmbedding

/-- A concrete set of original indices simultaneously retains the capped
tail, bounds the weak inverse spectrum, and controls the rank error. -/
theorem original_strong_cut_controls {k m : ℕ} (hk : 0<k) (hm : 0<m) (v : Fin (k+m)→ℝ)
    (vp : ∀j,0<v j) (norm : elementary v (k+1)=elementary v k)
    {t c ε : ℝ} (tp : 0<t) (cn : 0≤c) (tail : (∑j : Fin m,v (j.natAdd k))≤t)
    (loss : (∑j : Fin m,if c<v (j.natAdd k) then v (j.natAdd k) else 0)≤ε) :
    let P := originalStrongSet v t
    let S := ∑j : Fin m,v (j.natAdd k)
    m≤P.card ∧ (P.card:ℝ)≤m+(1+t)*S ∧ (∀i∉P,(v i)⁻¹≤t⁻¹) ∧
      S-ε ≤ ∑i∈P,min (v i) c := by
  let f := @finSumFinEquiv k m
  let z := v ∘ f
  let J := (univ : Finset (Fin k⊕Fin m)).filter (fun i=>z i≤t)
  let S := ∑j : Fin m,v (j.natAdd k)
  have small (j : Fin m) : z (.inr j)≤t :=
    (single_le_sum (s:=univ) (fun i _=>(vp (i.natAdd k)).le) (mem_univ j)).trans tail
  obtain ⟨ml,rank,_,weak,mass⟩ := strong_inverse_cut z (fun i=>vp _) t tp small
  have hs := (normalized_mass_bounds hk hm v vp norm).2
  change m≤(J.map f.toEmbedding).card ∧ _ ∧ _ ∧ _
  rw [card_map]
  refine ⟨by exact_mod_cast ml,?_,?_,?_⟩
  · change ((J.map f.toEmbedding).card:ℝ)≤_
    rw [card_map]
    exact rank.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity)))
  · intro i outside
    have miss : f.symm i∉J := by
      intro mem
      apply outside
      apply mem_map.mpr ⟨f.symm i,mem,?_⟩
      exact f.apply_symm_apply i
    simpa [z] using weak (f.symm i) miss
  · have cut := mass c cn
    have block (j : Fin m) :
        v (j.natAdd k)≤min (v (j.natAdd k)) c+(if c<v (j.natAdd k) then v (j.natAdd k) else 0) := by
      by_cases h : c<v (j.natAdd k)
      · rw [min_eq_right h.le,if_pos h]; linarith
      · rw [min_eq_left (not_lt.mp h),if_neg h,add_zero]
    have sm := sum_le_sum (s:=univ) (fun j _=>block j)
    rw [sum_add_distrib] at sm
    change S-ε≤∑i∈J.map f.toEmbedding,min (v i) c
    rw [sum_map]
    change (∑j : Fin m,min (v (j.natAdd k)) c)≤∑i∈J,min (v (f i)) c at cut
    change (∑j : Fin m,v (j.natAdd k))-ε≤∑i∈J,min (v (f i)) c
    linarith only [sm,loss,cut]

#print axioms original_strong_cut_controls
end VolumePaper.MultiEnd
