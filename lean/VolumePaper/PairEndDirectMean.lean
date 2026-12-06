import VolumePaper.PairEndPadding

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

private theorem dimension_cast_y {n m : ℕ} (h : n=m) (v : Fin m → ℝ) (k : ℕ) :
    y (v ∘ Fin.cast h) k=y v k := by subst m; rfl

/-- Delete all heads preceding the last one, then apply the singleton Newton
estimate. The total physical tail is normalized to one. -/
theorem direct_normalized_mean {r m : ℕ} (v : Fin ((r+1)+(m+1)) → ℝ) (vp : ∀i,0<v i)
    (mass : (∑j : Fin (m+1),v (j.natAdd (r+1)))=1) :
    let b := v ((Fin.last r).castAdd (m+1))
    y v (r+1)≤((r:ℝ)+2)*(b+1/2)/(b+1) := by
  let b := v ((Fin.last r).castAdd (m+1))
  let H : r+((m+1)+1)=(r+1)+(m+1) := by omega
  let w := v ∘ Fin.cast H
  let d := fun i : Fin ((m+1)+1) => w (i.natAdd r)
  have wp i : 0<w i := vp _
  have pad := ordered_mean_padding r ((m+1)+1) 1 (by omega) w wp
  have tail : (∑i : Fin (m+1),d i.succ)=1 := by
    convert mass using 1
    apply sum_congr rfl
    intro i _
    apply congrArg v
    apply Fin.ext
    simp [d,w,Fin.val_natAdd]; omega
  have bd : d 0=b := by apply congrArg v; apply Fin.ext; simp [b,d,w,Fin.val_natAdd]
  have upper := Diffuse.diffuse_mean (by decide : 1≤1) (by omega) d (fun i => wp _) 0
  rw [Diffuse.tailSum_zero,tail,bd] at upper
  have eq : y w (r+1)=y v (r+1) := dimension_cast_y H v _
  simp only [Nat.cast_one] at pad
  change (1+1:ℝ)/((r:ℝ)+1+1)*y w (r+1)≤y d 1 at pad
  rw [eq] at pad
  change y v (r+1)≤((r:ℝ)+2)*(b+1/2)/(b+1)
  have den : 0<(r:ℝ)+1+1 := by positivity
  have dp : 0<b+1 := by dsimp [b]; linarith [vp ((Fin.last r).castAdd (m+1))]
  norm_num at upper
  rw [div_mul_eq_mul_div,div_le_iff₀ den] at pad
  rw [le_div_iff₀ dp]
  have HH := (mul_le_mul_of_nonneg_right upper den.le)
  have Hx := mul_le_mul_of_nonneg_right (pad.trans HH) dp.le
  field_simp [dp.ne'] at Hx
  nlinarith only [Hx]

end
end VolumePaper.PairEnd
