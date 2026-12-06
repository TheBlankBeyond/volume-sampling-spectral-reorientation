import VolumePaper.PairSharp
import VolumePaper.PairMatchedMean

namespace VolumePaper.PairSharp
noncomputable section

/-- The finite-contrast omission loss, after inserting the physical sharp
numerator and the exact volume mean. -/
theorem sharp_loss_scalar {n : ℕ} (hn : 4≤n) {t : ℝ} (ht : 0<t) :
    1-F n t/Y n t = ((n:ℝ)-3)/(((n:ℝ)-1)*(n*t+1)*(n*t+3)) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  have hc : (((k+2).choose 2):ℝ) = ((k:ℝ)+2)*(k+1)/2 := by
    have h := Nat.add_one_mul_choose_eq (k+1) 1
    have hr : ((k:ℝ)+2)*(k+1) = ((k+2).choose 2:ℝ)*2 := by
      exact_mod_cast (by simpa only [Nat.choose_one_right] using h :
        (k+2)*(k+1) = (k+2).choose 2 * 2)
    linarith
  unfold F Y
  rw [hc]
  push_cast
  rw [show (k:ℝ)+2-1=k+1 by ring,show (k:ℝ)+2-3=k-1 by ring]
  field_simp
  ring

theorem shifted_loss {n : ℕ} (hn : 4≤n) {t p : ℝ} (ht : 0<t) (hp : 0≤p) :
    1-(p+F n t)/(p+Y n t) =
      Y n t/(Y n t+p)*(((n:ℝ)-3)/(((n:ℝ)-1)*(n*t+1)*(n*t+3))) := by
  rw [← sharp_loss_scalar hn ht]
  have hn' : (4:ℝ)≤n := by exact_mod_cast hn
  have hpos : 0 < Y n t := by
    have h : 0 < (n:ℝ)-1 := by linarith
    unfold Y
    positivity
  have hsum : 0<p+Y n t := by linarith
  rw [add_comm (Y n t) p]
  field_simp
  ring

end
end VolumePaper.PairSharp
