import VolumePaper.PairEndDirectGroupMerits
import VolumePaper.PairEndDirectPartition

namespace VolumePaper.PairEnd.DirectCover
open VolumePaper.PairEnd
open scoped BigOperators
noncomputable section

/-- Real lower merits at one normalized spectral point. Each grouped choice
uses its original positive loads, not independent eigenvalue samples. -/
structure PhysicalLowerMerits (p : Point) (X u : ℝ) : Prop where
  prefixLower : 1-p.a+3*p.b*p.a/(p.b+p.a*(1+p.h))≤X
  binary : 1+(p.b-p.h*p.a)/(2*p.b+p.h)+(p.b-p.a)*((1+2*p.b-p.a^2)/((1+2*p.b)^2-p.a^2))*
      (1/(1+p.h*(1+1/p.b)))≤X
  deletion : 2*(p.b+u)/(p.b+1)≤X
  tilt : ∀θ : ℝ,0≤θ → θ≤1 →
    let q := 1-θ+θ*p.h
    min (2*(p.b+q*u)/(p.b+q)) (p.b/(θ+(1-θ)*p.h)+(1-p.a-p.j))≤X
  grouped : ∀g : ℝ,0≤g → g≤max 0 ((1-p.a-2*p.j)/3) →
    ∃ (Y : Fin 3 → ℝ) (z : ℝ), (∑i,Y i)=1+2*p.a ∧
      (∀i,p.a+g≤Y i ∧ Y i≤min 1 (p.a+(1-p.a+2*p.j)/3)) ∧
      1/3≤z ∧ z≤(1+2*p.a)/3 ∧ z^2*(z+1+2*p.a)=4*(Y 0*Y 1*Y 2) ∧
      min (p.b+(1-p.a-p.j)) (1+symmetricMerit p.b p.a g (1+z))≤X ∧
      (1+z≤p.b/p.h+p.b-2*p.a →
        min (p.b+(1-p.a-p.j)) (1+determinantMerit p.b p.h p.a g (1+z))≤X)

end
end VolumePaper.PairEnd.DirectCover
