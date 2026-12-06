import VolumePaper.PairEndIntervals
import VolumePaper.PairEndFiveWeakCore

namespace VolumePaper.PairEnd.FiveWeak
open Finset VolumePaper.PairEnd.Cover
open scoped BigOperators Classical
noncomputable section

abbrev I := Cover.Interval
def invI (x : I) : I := ⟨Cover.S^2/x.hi,-((-(Cover.S^2))/x.lo)⟩
def squareI (x : I) : I := ⟨max 0 (mulI x x).lo,(mulI x x).hi⟩

theorem square_holds {x : ℝ} {X : I} (h : Holds X x) : Holds (squareI X) (x^2) := by
  have m := h.mul h
  constructor
  · change Cover.val (max 0 (mulI X X).lo)≤x^2
    rw [val_max,val_zero,pow_two]
    exact max_le (mul_self_nonneg _) m.1
  · simpa only [squareI,pow_two] using m.2


private theorem inverse_floor (i p : ℤ) (hi : 0 < i) (h : p * i ≤ S ^ 2) : Cover.val p≤(Cover.val i)⁻¹ := by
  have si : (0:ℝ)<(S:ℝ) := by norm_num [S]
  have ip : (0:ℝ)<(i:ℝ) := by exact_mod_cast hi
  have hr : (p:ℝ)*i≤(S:ℝ)^2 := by exact_mod_cast h
  unfold Cover.val
  rw [inv_div,div_le_div_iff₀ si ip]
  simpa only [pow_two] using hr

theorem inv_holds {X : I} {x : ℝ} (h : Holds X x) (pos : 0<X.lo) : Holds (invI X) x⁻¹ := by
  have si : (0:ℝ)<(S:ℝ) := by norm_num [S]
  have lo : 0<Cover.val X.lo := div_pos (by exact_mod_cast pos) si
  have xp := lo.trans_le h.1
  have hi : 0<X.hi := by
    have z := xp.trans_le h.2
    have u : (0:ℝ)<(X.hi:ℝ) := (div_pos_iff_of_pos_right si).mp z
    exact_mod_cast u
  have upper : (Cover.val X.lo)⁻¹≤Cover.val (-((-(S^2))/X.lo)) := by
    have fact := Int.ediv_mul_le (-(S^2)) pos.ne'
    have realFact : (((-(S^2))/X.lo:ℤ):ℝ)*(X.lo:ℝ)≤-((S:ℝ)^2) := by exact_mod_cast fact
    simp only [Cover.val,Int.cast_neg,inv_div]
    rw [div_le_div_iff₀ (by exact_mod_cast pos) si]
    nlinarith only [realFact]
  exact ⟨(inverse_floor _ _ hi (Int.ediv_mul_le _ hi.ne')).trans (inv_anti₀ xp h.2),
    (inv_anti₀ lo h.1).trans upper⟩

theorem sum3_holds (I : Fin 3→Cover.Interval) (x : Fin 3→ℝ) (h : ∀i,Holds (I i) (x i)) :
    Holds (addI (addI (I 0) (I 1)) (I 2)) (∑i,x i) := by
  rw [Fin.sum_univ_three];exact ((h 0).add (h 1)).add (h 2)

end
end VolumePaper.PairEnd.FiveWeak

