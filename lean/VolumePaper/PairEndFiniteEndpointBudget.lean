import VolumePaper.PairEndFiniteEndpointSlabs
import VolumePaper.PairEndFiniteHeadSaving
import VolumePaper.PairEndFiniteHeadLoss

namespace VolumePaper.PairEnd.FiniteEndpoint
open Matrix VolumePaper.Model
noncomputable section

def loss (A g el eu h : ℝ) := (eu+A)*((3+h)*eu/4-(1-h)*g/2)-(1+h)*g*(el-g)
def allowance (R t el U h : ℝ) := R*(el-t)+(1+t)*(1+h)*(1-U)/(1+2/R+1/(2*R^2))

theorem leaf_budget {m : ℕ} {B : Box} {R k : ℚ} (ok : pass m R B k=true)
    {h : ℝ} (hp : 0≤h) (h1 : h≤1) :
    let d := bounds m B k
    loss B.a1 d.g d.etaLo d.etaHi h≤allowance R (target m) d.etaLo d.u h := by
  let d := bounds m B k
  let D := fun h : ℝ => allowance R (target m) d.etaLo d.u h-loss B.a1 d.g d.etaLo d.etaHi h
  have endpoint (t:ℚ) (rt : budget m R B d t) : 0≤D (t:ℝ) := by
    unfold budget at rt
    have q := Rat.cast_le (K:=ℝ) |>.mpr rt
    push_cast at q
    exact sub_nonneg.mpr q
  have pair := (of_decide_eq_true ok).2.2.2.2
  have atZero : 0≤D 0 := by simpa using endpoint 0 pair.1
  have atOne : 0≤D 1 := by simpa using endpoint 1 pair.2
  have linear : D h = D 0+(D 1-D 0)*h := by dsimp [D,allowance,loss];ring
  apply sub_nonneg.mp
  change 0≤D h
  rw [linear]
  exact finite_head_affine _ _ h hp h1 atZero (by linarith only [atOne])

theorem leaf_loss_dominates {a b A g η el eu a1 : ℝ} (Q : Square 2) (bp : 0<b) (ab : b≤a)
    (Ap : 0≤A) (A1 : A≤a1) (gp : 0≤g) (lo : el≤η) (hi : η≤eu)
    (tr : Q.trace=η) (floor : (Q-g • 1).PosSemidef) (angle : Q 1 1≤3*η/4-g/2) :
    b*((diagonal ![a,b]+Q)⁻¹*(Q*Q+A • Q)).trace≤loss a1 g el eu (b/a) := by
  let h := b/a
  have hp : 0≤h := div_nonneg bp.le (bp.trans_le ab).le
  have h1 : h≤1 := (div_le_one (bp.trans_le ab)).mpr ab
  have traceLo := (two_head_floor_invariants Q g floor).1
  rw [tr] at traceLo
  have ep : 0≤η := by linarith only [gp,traceLo]
  have th : 0≤(3+h)*η/4-(1-h)*g/2 := by
    nlinarith only [traceLo,gp,mul_nonneg hp ep,mul_nonneg hp gp]
  have mon : (3+h)*η/4-(1-h)*g/2≤(3+h)*eu/4-(1-h)*g/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hi (show 0≤3+h by linarith only [hp])]
  have prod := mul_le_mul (add_le_add hi A1) mon th (add_nonneg (ep.trans hi) (Ap.trans A1))
  have mult : (1+h)*g*(el-g)≤(1+h)*g*(η-g) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right lo _) (mul_nonneg (by linarith only [hp]) gp)
  have cmp := finite_rotated_head_loss Q a b A g η bp ab Ap gp tr floor angle
  change b*((diagonal ![a,b]+Q)⁻¹*(Q*Q+A • Q)).trace≤loss A g η η h at cmp
  apply cmp.trans
  dsimp only [loss]
  linarith only [mult,prod]

end
end VolumePaper.PairEnd.FiniteEndpoint

