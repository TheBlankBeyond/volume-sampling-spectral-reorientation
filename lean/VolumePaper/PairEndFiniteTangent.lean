import VolumePaper.PairEndFinitePhysicalSaving
import VolumePaper.PairEndTerminalOccupancyMixture

namespace VolumePaper.PairEnd
open Finset
noncomputable section

def tangentPoly (a L x : ℝ) := a*x^3/3-L*x^2/2
private def tangentSlope (a L x : ℝ) := a*x^2-L*x

private theorem tangent_poly_upper {a L b x y : ℝ} (ap : 0≤a) (bx : x≤b) (by' : y≤b)
    (curv : 2*a*b≤L) :
    tangentPoly a L x≤tangentPoly a L y+tangentSlope a L y*(x-y) := by
  have k : 0≤3*L-2*a*x-4*a*y := by
    nlinarith only [curv,mul_le_mul_of_nonneg_left bx ap,mul_le_mul_of_nonneg_left by' ap]
  dsimp only [tangentPoly,tangentSlope]
  nlinarith only [mul_nonneg (sq_nonneg (x-y)) k]

private theorem tangent_slope_order {a L b x y : ℝ} (ap : 0≤a) (xy : y≤x) (xb : x≤b)
    (curv : 2*a*b≤L) : tangentSlope a L x≤tangentSlope a L y := by
  have cap : 0≤L-a*(x+y) := by
    nlinarith only [curv,mul_le_mul_of_nonneg_left xb ap,mul_le_mul_of_nonneg_left (xy.trans xb) ap]
  dsimp only [tangentSlope]
  nlinarith only [mul_nonneg (sub_nonneg.mpr xy) cap]

/-- A finite water-filled comparator has three distinguished coordinates and
    a uniform remainder. Prefix inequalities and a cubic tangent comparison
    suffice on the original weights, with a scalar count for unused slots. -/
theorem three_prefix_tangent {r : ℕ} (w : Fin (r+3)→ℝ) (b N X J F D : ℝ)
    (b0 : 0≤b) (cap : ∀i,w i≤b) (size : (r:ℝ)≤N) (mass : ∑i,w i=1)
    (Xb : X≤b) (JX : J≤X) (FJ : F≤J) (DF : D≤F)
    (total : X+J+F+N*D=1) (p1 : X≤w 0) (p2 : X+J≤w 0+w 1) (p3 : X+J+F≤w 0+w 1+w 2)
    (a L : ℝ) (ap : 0≤a) (curv : 2*a*b≤L) :
    (∑i,tangentPoly a L (w i))≤tangentPoly a L X+tangentPoly a L J+tangentPoly a L F+N*tangentPoly a L D := by
  let f := tangentPoly a L
  let g := tangentSlope a L
  let R := fun i : Fin r => w i.succ.succ.succ
  have db := DF.trans (FJ.trans (JX.trans Xb))
  have dx := tangent_slope_order ap JX Xb curv
  have dj := tangent_slope_order ap FJ (JX.trans Xb) curv
  have df := tangent_slope_order ap DF (FJ.trans (JX.trans Xb)) curv
  have s : (∑i : Fin r,f (R i))≤∑i : Fin r,(f D+g D*(R i-D)) :=
    sum_le_sum (fun i _ => tangent_poly_upper ap (cap _) db curv)
  have simpR : (∑i : Fin r,(f D+g D*(R i-D)))=(r:ℝ)*(f D-g D*D)+g D*∑i,R i := by
    simp_rw [mul_sub,show ∀i:Fin r,f D+(g D*R i-g D*D)=(f D-g D*D)+g D*R i by intro i;ring]
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
    ring
  rw [simpR] at s
  have z := tangent_poly_upper (x:=0) ap b0 db curv
  have z0 : 0≤f D-g D*D := by simpa [f,g,tangentPoly,tangentSlope] using z
  have fill := s.trans (add_le_add_left (mul_le_mul_of_nonneg_right size z0) _)
  have hA := tangent_poly_upper ap (cap 0) Xb curv
  have hJ := tangent_poly_upper ap (cap 1) (JX.trans Xb) curv
  have hF := tangent_poly_upper ap (cap 2) (FJ.trans (JX.trans Xb)) curv
  have all : (∑i,w i)=w 0+(w 1+(w 2+∑i,R i)) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ];rfl
  have allF : (∑i,f (w i))=f (w 0)+(f (w 1)+(f (w 2)+∑i,f (R i))) := by
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ];rfl
  change (∑i,f (w i))≤_
  rw [allF]
  rw [mass] at all
  have rem : ∑i,R i=N*D-(w 0-X)-(w 1-J)-(w 2-F) := by linarith only [all,total]
  rw [rem] at fill
  change g X≤g J at dx
  change g J≤g F at dj
  change g F≤g D at df
  change f (w 0)≤f X+g X*(w 0-X) at hA
  change f (w 1)≤f J+g J*(w 1-J) at hJ
  change f (w 2)≤f F+g F*(w 2-F) at hF
  change _≤f X+f J+f F+N*f D
  nlinarith only [fill,hA,hJ,hF,mul_nonneg (sub_nonneg.mpr dx) (sub_nonneg.mpr p1),
    mul_nonneg (sub_nonneg.mpr dj) (sub_nonneg.mpr p2),mul_nonneg (sub_nonneg.mpr df) (sub_nonneg.mpr p3)]

end
end VolumePaper.PairEnd

