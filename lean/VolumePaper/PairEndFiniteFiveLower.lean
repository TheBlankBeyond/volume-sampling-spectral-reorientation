import VolumePaper.PairEndFiniteWaterfilledHeads
import VolumePaper.PairEndFiniteCompactMomentBounds

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open Finset VolumePaper.Model VolumePaper.Diffuse
noncomputable section

def fiveLow (B : Box) (f : ℤ) : ℤ :=
  max (bounds B).low ((S-mu B.a1 B.a1-mu B.j1 B.j1-mu f (S-B.a0-B.j0))/2)

theorem third_moment_lower {m : ℕ} (w : Fin (m+3)→ℝ) (wp : ∀i,0≤w i)
    (ord : Antitone w) (mass : ∑i,w i=1) (a j f : ℝ)
    (cap : w 2≤f) (al : 0≤a) (aj : a≤w 0) (jl : 0≤j) (jj : j≤w 1) :
    (1-(w 0)^2-(w 1)^2-f*(1-a-j))/2≤elementary w 2 := by
  let R := fun i : Fin (m+1) => w i.succ.succ
  have q (i : Fin (m+1)) : R i≤f := (ord (show (2:Fin (m+3)) ≤ i.succ.succ by change (2:ℕ) ≤ i.val+1+1;omega)).trans cap
  have sq : (∑i,(R i)^2)≤f*∑i,R i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    simpa [pow_two] using mul_le_mul_of_nonneg_right (q i) (wp _)
  have M : (∑i,w i)=w 0+(w 1+∑i,R i) := by rw [Fin.sum_univ_succ,Fin.sum_univ_succ];rfl
  have Q : (∑i,(w i)^2)=(w 0)^2+((w 1)^2+∑i,(R i)^2) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ];rfl
  have upper : (∑i,R i)≤1-a-j := by linarith only [mass,M,aj,jj]
  have fp := (wp 2).trans cap
  have tot := esp_two_moment w univ
  rw [mass,Q] at tot
  change _≤espOn w univ 2
  linarith only [tot,sq,mul_le_mul_of_nonneg_left upper fp]

theorem five_low_encoding {m : ℕ} (w : Fin (m+3)→ℝ) (wp : ∀i,0≤w i)
    (ord : Antitone w) (mass : ∑i,w i=1) (B : Box) (f : ℤ)
    (cap : w 2≤realUnit f) (al : 0≤B.a0) (jl : 0≤B.j0)
    (aj : realUnit B.a0≤w 0) (au : w 0≤realUnit B.a1)
    (jj : realUnit B.j0≤w 1) (ju : w 1≤realUnit B.j1)
    (old : realUnit (bounds B).low≤elementary w 2) : realUnit (fiveLow B f)≤elementary w 2 := by
  have z := third_moment_lower w wp ord mass _ _ _ cap (realUnit_nonneg al) aj (realUnit_nonneg jl) jj
  have xq := (mul_le_mul au au (wp _) ((wp _).trans au)).trans (rounded_product_upper _ _)
  have jq := (mul_le_mul ju ju (wp _) ((wp _).trans ju)).trans (rounded_product_upper _ _)
  have fq := rounded_product_upper f (S-B.a0-B.j0)
  have zq := rounded_divisor_lower (S-mu B.a1 B.a1-mu B.j1 B.j1-mu f (S-B.a0-B.j0)) (y:=2) (by decide)
  simp only [realUnit_sub,realUnit_scale,Nat.cast_ofNat] at fq zq
  rw [fiveLow,realUnit_max]
  exact max_le old (by nlinarith only [xq,jq,fq,zq,z])

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
