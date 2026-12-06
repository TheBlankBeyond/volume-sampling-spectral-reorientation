import VolumePaper.PairEndDirectNormalizedDust

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators
noncomputable section

def dustU (A B : ℝ) := (1-A^2-B^2)/2
def dustV (A B : ℝ) := (1-3*(A^2+B^2)+2*(A^3+B^3))/6
def dustQuot (b h A B : ℝ) :=
  (b*(b+dustU A B)+h*(b*dustU A B+dustV A B))/(b*(b+1)+h*(b+dustU A B))

theorem dust_moment_bounds {A B : ℝ} (ap : 0≤A) (bp : 0≤B) (mass : A+B≤1) :
    0≤dustU A B ∧ dustU A B≤1 ∧ 0≤dustV A B ∧ dustV A B≤dustU A B^2 := by
  let R := 1-A-B
  have rp : 0≤R := by dsimp [R];linarith
  have total : A+B+R=1 := by dsimp [R];ring
  have uu : dustU A B=A*B+(A+B)*R+R^2/2 := by
    dsimp [dustU]; rw [show (1:ℝ)=(A+B+R)^2 by rw [total];norm_num]; ring
  have vv : dustV A B=A*B*R+(A+B)*R^2/2+R^3/6 := by dsimp [dustV,R];ring
  refine ⟨uu ▸ by positivity,by dsimp [dustU]; nlinarith only [sq_nonneg A,sq_nonneg B],vv ▸ by positivity,?_⟩
  rw [vv,uu]
  conv_lhs => rw [←mul_one (A*B*R+(A+B)*R^2/2+R^3/6),←total]
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem dust_heads_monotone {b C h H A B : ℝ} (bp : 0<b) (bc : b≤C) (hl : 0≤h) (hu : h≤H)
    (ap : 0≤A) (jp : 0≤B) (mass : A+B≤1) : dustQuot b H A B≤dustQuot C h A B := by
  let U := dustU A B
  let V := dustV A B
  obtain ⟨u0,u1,v0,vv⟩ := dust_moment_bounds ap jp mass
  change 0≤U at u0
  change U≤1 at u1
  change 0≤V at v0
  change V≤U^2 at vv
  have vu : V≤U := by nlinarith only [vv,mul_nonneg u0 (sub_nonneg.mpr u1)]
  have uu0 := sub_nonneg.mpr u1
  have uv0 := sub_nonneg.mpr vu
  have vv0 := sub_nonneg.mpr vv
  have cp := bp.trans_le bc
  have hH := hl.trans hu
  have den {x z : ℝ} (xp : 0<x) (zp : 0≤z) : 0<x*(x+1)+z*(x+U) := by positivity
  let q := fun x z => (x*(x+U)+z*(x*U+V))/(x*(x+1)+z*(x+U))
  change q b H≤q C h
  apply le_trans (b:=q b h)
  · dsimp only [q];rw [div_le_div_iff₀ (den bp hH) (den bp hl)]
    have diff : 0≤(H-h)*b*(b^2*(1-U)+b*(U-V)+(U^2-V)) := by
      apply mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) bp.le)
      positivity
    nlinarith only [diff]
  · dsimp only [q];rw [div_le_div_iff₀ (den bp hl) (den cp hl)]
    have diff : 0≤(C-b)*(b*C*(1+h)*(1-U)+h*(b+C)*(U-V)+h*(1+h)*(U^2-V)) := by
      apply mul_nonneg (sub_nonneg.mpr bc)
      positivity
    nlinarith only [diff]

end
end VolumePaper.PairEnd

