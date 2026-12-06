import VolumePaper.PairEndFiniteWaterfilledHeads
import VolumePaper.PairEndFiniteCompactArithmetic

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact
open VolumePaper.PairEnd

def ratUnit (x : ℤ) : ℚ := x/(S:ℚ)

def waterRat (N : ℕ) (a j f : ℤ) : ℚ × ℚ :=
  let m : ℚ := N
  let A := ratUnit a
  let J := ratUnit j
  let F := ratUnit f
  let x := max (max (max A J) F) (1/(m+3))
  let t := max (max J F) ((1-x)/(m+2))
  let z := max F ((1-x-t)/(m+1))
  let d := (1-x-t-z)/m
  let sq := x^2+t^2+z^2+m*d^2
  let cu := x^3+t^3+z^3+m*d^3
  ((1-sq)/2,(1-3*sq+2*cu)/6)

def fiveMoments (N : ℕ) (B : Box) (f : ℤ) : Moments :=
  let (u,v) := waterRat N B.a0 B.j0 f
  ⟨⌊u*(S:ℚ)⌋,⌈u*(S:ℚ)⌉,⌈v*(S:ℚ)⌉⟩

noncomputable section

private theorem rat_water_cast (N : ℕ) (a j f : ℤ) :
    let c := waterfilledTail N (realUnit a) (realUnit j) (realUnit f)
    (((waterRat N a j f).1 : ℚ) : ℝ)=c.U N ∧
      (((waterRat N a j f).2 : ℚ) : ℝ)=c.V N := by
  dsimp only [waterRat,ratUnit,WaterfilledTail.U,WaterfilledTail.V,WaterfilledTail.secondSum,
    WaterfilledTail.thirdSum,waterfilledTail,realUnit]
  push_cast
  exact ⟨rfl,rfl⟩

private theorem rat_round (p : ℚ) :
    realUnit ⌊p*(S:ℚ)⌋≤(p:ℝ) ∧ (p:ℝ)≤realUnit ⌈p*(S:ℚ)⌉ := by
  have lo := Int.floor_le (p*(S:ℚ))
  have up := Int.le_ceil (p*(S:ℚ))
  have hS : (0:ℝ)<S := by norm_num [S]
  refine ⟨(div_le_iff₀ hS).mpr ?_,(le_div_iff₀ hS).mpr ?_⟩
  · exact_mod_cast lo
  · exact_mod_cast up

theorem waterfilled_encoding (N : ℕ) (B : Box) (f : ℤ) :
    let c := waterfilledTail N (realUnit B.a0) (realUnit B.j0) (realUnit f)
    let q := fiveMoments N B f
    realUnit q.lower≤c.U N ∧ c.U N≤realUnit q.upper ∧ c.V N≤realUnit q.third := by
  obtain ⟨u,v⟩ := rat_water_cast N B.a0 B.j0 f
  have a := rat_round (waterRat N B.a0 B.j0 f).1
  have b := rat_round (waterRat N B.a0 B.j0 f).2
  dsimp only
  rw [←u,←v]
  exact ⟨a.1,a.2,b.2⟩

end
end VolumePaper.PairEnd.DirectCover.FiniteCompact
