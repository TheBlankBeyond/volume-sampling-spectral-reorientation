import VolumePaper.PairEndFiniteNormalizedMean
import VolumePaper.PairEndDirectDustOrder

namespace VolumePaper.PairEnd
noncomputable section

def finiteQuot (b h U V : ℝ) :=
  (b*(b+U)+h*(b*U+V))/(b*(b+1)+h*(b+U))

theorem finite_flat_moments {N A J : ℝ} (N2 : 2≤N) (Ap : 0≤A) (Jp : 0≤J) (mass : A+J≤1) :
    0≤finiteU N A J ∧ finiteU N A J≤1 ∧ 0≤finiteV N A J ∧ finiteV N A J≤(finiteU N A J)^2 := by
  let R := 1-A-J
  let w := (N-1)/(2*N)
  let k := (N-1)*(N-2)/(6*N^2)
  have n : 0<N := by linarith only [N2]
  have nm : 0≤N-1 := by linarith only [N2]
  have nn : 0≤N-2 := by linarith only [N2]
  have rp : 0≤R := by dsimp [R];linarith only [mass]
  have wp : 0≤w := by dsimp [w];positivity
  have kp : 0≤k := by dsimp [k];positivity
  have w1 : w≤1 := by dsimp [w];apply (div_le_iff₀ (by positivity)).mpr;linarith only [n]
  have kw : k≤w^2 := by
    dsimp only [k,w];field_simp [n.ne']
    nlinarith only [mul_nonneg nm (show 0≤N+1 by linarith only [n])]
  have wk : 0≤w-k := by nlinarith only [kw,mul_nonneg wp (sub_nonneg.mpr w1)]
  have total : A+J+R=1 := by dsimp [R];ring
  have ue : finiteU N A J=A*J+(A+J)*R+w*R^2 := by
    unfold finiteU;dsimp only [w];change (1-A^2-J^2-R^2/N)/2=_
    field_simp [n.ne']
    nlinarith only [congrArg (fun x:ℝ => N*x^2) total]
  have ve : finiteV N A J=A*J*R+(A+J)*w*R^2+k*R^3 := by
    dsimp only [finiteV,k,w,R];ring
  refine ⟨ue ▸ by positivity,?_,ve ▸ by positivity,?_⟩
  · dsimp [finiteU];nlinarith only [sq_nonneg A,sq_nonneg J,div_nonneg (sq_nonneg (1-A-J)) n.le]
  · rw [ue,ve]
    conv_lhs => rw [←mul_one (A*J*R+(A+J)*w*R^2+k*R^3),←total]
    apply sub_nonneg.mp
    have eq : (A*J+(A+J)*R+w*R^2)^2-(A*J*R+(A+J)*w*R^2+k*R^3)*(A+J+R)=
        A^2*J^2+A*J*(A+J)*R+((A^2+J^2)*(1-w)+A*J)*R^2+(A+J)*(w-k)*R^3+(w^2-k)*R^4 := by ring
    rw [eq]
    have w' := sub_nonneg.mpr w1
    have k' := sub_nonneg.mpr kw
    positivity

theorem finite_heads_monotone {b C h H U V : ℝ} (bp : 0<b) (bc : b≤C) (hl : 0≤h) (hu : h≤H)
    (u0 : 0≤U) (u1 : U≤1) (v0 : 0≤V) (vv : V≤U^2) : finiteQuot b H U V≤finiteQuot C h U V := by
  have vu : V≤U := by nlinarith only [vv,mul_nonneg u0 (sub_nonneg.mpr u1)]
  have uu0 := sub_nonneg.mpr u1
  have uv0 := sub_nonneg.mpr vu
  have vv0 := sub_nonneg.mpr vv
  have cp := bp.trans_le bc
  have hH := hl.trans hu
  have den {x z : ℝ} (xp : 0<x) (zp : 0≤z) : 0<x*(x+1)+z*(x+U) := by positivity
  apply le_trans (b:=finiteQuot b h U V)
  · dsimp only [finiteQuot];rw [div_le_div_iff₀ (den bp hH) (den bp hl)]
    have diff : 0≤(H-h)*b*(b^2*(1-U)+b*(U-V)+(U^2-V)) := by positivity
    nlinarith only [diff]
  · dsimp only [finiteQuot];rw [div_le_div_iff₀ (den bp hl) (den cp hl)]
    have diff : 0≤(C-b)*(b*C*(1+h)*(1-U)+h*(b+C)*(U-V)+h*(1+h)*(U^2-V)) := by positivity
    nlinarith only [diff]

end
end VolumePaper.PairEnd

