import VolumePaper.MultiEndReserveBudget
import VolumePaper.MultiEndHarmonicMass

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

/-- Apply the median and reserve estimates at any scaled weak-head cutoff.
If a weak head exists, every tail eigenvalue lies below the same cutoff. -/
theorem scaled_head_cut {k m r : ℕ} (rp : 0<r) (rk : 2*r≤k)
    (v : Fin (k+m)→ℝ) (vp : ∀j,0<v j) (hs : Antitone v) {W γ : ℝ}
    (wp : 0<W) (scale : 1≤γ) (head : (∑i : Fin k,1/(1+v (i.castAdd m)))≤W)
    (big : 8*W<(k:ℝ)) :
    ∃l : ℕ,(l:ℝ)≤2*W ∧ r+l≤k ∧
      (∀i : Fin r,(k:ℝ)/(4*γ*W)≤v ⟨i.val,by have := i.isLt; omega⟩) ∧
      ((k:ℝ)/(8*γ*W))*(∑i : Fin (k-r-l),(v ⟨r+i.val,by have := i.isLt; omega⟩)⁻¹)≤(k-r-l:ℕ) ∧
      (∀j : Fin (k+m),j.val<k-l → 1≤γ*v j) ∧
      (0<l → ∀j : Fin m,γ*v (j.natAdd k)≤1) := by
  classical
  let w (i : Fin k) := γ*v (i.castAdd m)
  have gp : 0<γ := by linarith
  have pos i : 0<w i := mul_pos gp (vp _)
  have order : Antitone w := fun i j h => mul_le_mul_of_nonneg_left (hs h) gp.le
  have lim : (∑i,1/(1+w i))≤W := by
    apply le_trans _ head
    apply sum_le_sum
    intro i _
    apply one_div_le_one_div_of_le (by have := vp (i.castAdd m); positivity)
    have lower := mul_le_mul_of_nonneg_right scale (vp (i.castAdd m)).le
    dsimp only [w]
    linarith
  let R := univ.filter (fun i => w i<1)
  let l := R.card
  obtain ⟨ll,fit,median,pp,bound,mean⟩ := protected_head_thresholds rp rk w pos order wp lim big
  change (l:ℝ)≤2*W at ll
  change r+l≤k at fit
  let p := k-r-l
  let idx (i : Fin p) : Fin (k+m) := ⟨r+i.val,by have := i.isLt; dsimp only [p] at *; omega⟩
  let V := ∑i : Fin p,(v (idx i))⁻¹
  have inv (i : Fin p) : (w ⟨r+i.val,by have := i.isLt; dsimp only [p] at *; omega⟩)⁻¹=
      γ⁻¹*(v (idx i))⁻¹ := by simp [w,idx,mul_comm]
  simp only [inv,←mul_sum] at bound
  change γ⁻¹*V≤2*W at bound
  have scaled : V≤γ*(2*W) := by
    calc V = γ*(γ⁻¹*V) := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left bound gp.le
  have nr : k≤4*p := by
    dsimp only [p]
    have small : 4*l<k := by exact_mod_cast (show 4*(l:ℝ)<k by linarith)
    omega
  refine ⟨l,ll,fit,?_,?_,?_,?_⟩
  · intro i
    let j : Fin k := ⟨i.val,by have := i.isLt; omega⟩
    have before : j≤(⟨r-1,by omega⟩ : Fin k) := by change i.val≤r-1; have := i.isLt; omega
    have mid := median.trans (order before)
    apply (div_le_iff₀ (by positivity)).mpr
    have q := (div_le_iff₀ (by positivity)).mp mid
    change (k:ℝ)≤γ*v ⟨i.val,_⟩*(4*W) at q
    linarith only [q]
  · change (k:ℝ)/(8*γ*W)*V≤p
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have q := mul_le_mul_of_nonneg_left scaled (Nat.cast_nonneg k)
    have n : (k:ℝ)≤4*p := by exact_mod_cast nr
    have g := mul_le_mul_of_nonneg_right n (show 0≤γ*(2*W) by positivity)
    linarith only [q,g]
  · intro j before
    let i : Fin k := ⟨j.val,by omega⟩
    exact strong_before_weak_suffix w order i before
  · intro nonempty j
    obtain ⟨i,hi⟩ := card_pos.mp nonempty
    have weak := (mem_filter.mp (show i∈R from hi)).2
    have hle : i.castAdd m≤j.natAdd k := by change i.val≤k+j.val; have := i.isLt; omega
    exact (mul_le_mul_of_nonneg_left (hs hle) gp.le).trans (le_of_lt weak)

#print axioms scaled_head_cut
end VolumePaper.MultiEnd

