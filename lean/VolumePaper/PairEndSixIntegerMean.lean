import VolumePaper.PairEndSixExplicitCore
import VolumePaper.PairEndIntegerWaterMoments

namespace VolumePaper.PairEnd.SixExplicitCore
open DirectCover.FiniteCompact

/-- Numerator and denominator for the exact six-coordinate upper mean.
The common water-filling grid keeps the replay in the integers. -/
def sixMeanFraction (B : FiveSpectral.Box) : ℤ×ℤ :=
  let g := integerWaterGrid 1 B.a.lo B.j.lo B.f.lo
  let D := g.scale
  let b := 24*B.b.hi
  let h := 24*B.h.lo
  let U := D^2-g.squares 1
  let V := D^3-3*D*g.squares 1+2*g.cubes 1
  (6*D^2*b^2+3*D*b*U+3*h*b*U+h*V,
   D*(2*D*b*(b+D)+2*D*h*b+h*U))

def sixMeanInteger (B : FiveSpectral.Box) (K : ℤ) : Prop :=
  0<(sixMeanFraction B).2 ∧
  300000001*FiveSpectral.S*(sixMeanFraction B).1≤360000000*K*(sixMeanFraction B).2

instance (B K) : Decidable (sixMeanInteger B K) := by unfold sixMeanInteger; infer_instance

theorem sixMeanInteger_sound (B : FiveSpectral.Box) (K : ℤ) (h : sixMeanInteger B K) :
    (5/6+1/360000000)*sixMeanRat B≤FiveSpectral.q K := by
  let g := integerWaterGrid 1 B.a.lo B.j.lo B.f.lo
  let D : ℚ := g.scale
  let b : ℚ := 24*B.b.hi
  let hh : ℚ := 24*B.h.lo
  let U : ℚ := D^2-g.squares 1
  let V : ℚ := D^3-3*D*g.squares 1+2*g.cubes 1
  have D0 : D=24*FiveSpectral.S := by
    norm_num [D,g,integerWaterGrid,FiveSpectral.S,DirectCover.S]
  have Dp : 0<D := by rw [D0]; norm_num [FiveSpectral.S]
  obtain ⟨_,x,j,f,t⟩ := integer_water_coordinates 1 (by decide) B.a.lo B.j.lo B.f.lo
  have moments : waterRat 1 B.a.lo B.j.lo B.f.lo=(U/(2*D^2),V/(6*D^3)) := by
    unfold waterRat
    dsimp only
    rw [t,f,j,x]
    norm_num only [Nat.cast_one,one_mul]
    congr 1 <;> dsimp only [U,V,WaterGrid.squares,WaterGrid.cubes,D,g] <;> push_cast <;> field_simp <;> ring
  have castN : ((sixMeanFraction B).1:ℚ)=6*D^2*b^2+3*D*b*U+3*hh*b*U+hh*V := by
    unfold sixMeanFraction
    push_cast
    rfl
  have castD : ((sixMeanFraction B).2:ℚ)=D*(2*D*b*(b+D)+2*D*hh*b+hh*U) := by
    unfold sixMeanFraction
    push_cast
    rfl
  have br : FiveSpectral.q B.b.hi=b/D := by
    simp only [FiveSpectral.q,b,D0]
    norm_num [FiveSpectral.S]
    <;> ring
  have hr : FiveSpectral.q B.h.lo=hh/D := by
    simp only [FiveSpectral.q,hh,D0]
    norm_num [FiveSpectral.S]
    <;> ring
  have denp : 0<((sixMeanFraction B).2:ℚ) := by exact_mod_cast h.1
  have equal : sixMeanRat B=((sixMeanFraction B).1:ℚ)/((sixMeanFraction B).2:ℚ) := by
    have d2 : 2*D*b*(b+D)+2*D*hh*b+hh*U≠0 := by
      have q : D*(2*D*b*(b+D)+2*D*hh*b+hh*U)≠0 := (castD ▸ denp).ne'
      exact (mul_ne_zero_iff.mp q).2
    unfold sixMeanRat
    rw [moments,br,hr,castN,castD]
    dsimp only
    field_simp [Dp.ne',d2]
    <;> ring
  rw [equal,←mul_div_assoc,(div_le_iff₀ denp)]
  unfold FiveSpectral.q
  have H : (300000001:ℚ)*FiveSpectral.S*(sixMeanFraction B).1≤
      (360000000:ℚ)*K*(sixMeanFraction B).2 := by exact_mod_cast h.2
  have sk : (0:ℚ)<FiveSpectral.S := by norm_num [FiveSpectral.S]
  rw [show (5/6+1/360000000:ℚ)=300000001/360000000 from by norm_num]
  have c : (0:ℚ)<360000000 := by norm_num
  apply (mul_le_mul_iff_right₀ (mul_pos c sk)).mp
  convert H using 1 <;> field_simp [sk.ne'] <;> ring

#print axioms sixMeanInteger_sound
end VolumePaper.PairEnd.SixExplicitCore
