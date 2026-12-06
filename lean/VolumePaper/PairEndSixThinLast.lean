import VolumePaper.MultiEndAppendedMean
import VolumePaper.MultiEndFiniteScreen
import VolumePaper.PairEndFiveExactAssembly

namespace VolumePaper.PairEnd.SixExplicitCore
open Matrix Finset VolumePaper.Model VolumePaper.MultiEnd
open scoped BigOperators
noncomputable section

def keepFive (v : Fin 6→ℝ) : Fin 5→ℝ := fun i=>v i.castSucc

/-- A tiny last tail is handled by the strictly stronger five-row constant.
The volume mean is that of the original six-coordinate positive spectrum. -/
theorem six_thin_last
    (five : ∀ w : Fin 5→ℝ,(∀i,0<w i) → fiveDirectConstant<rho w 2)
    (v : Fin 6→ℝ) (vp : ∀i,0<v i) (ord : Antitone v)
    (mass : v 2+v 3+v 4+v 5=1) (tiny : v 5≤1/1000) :
    (5:ℝ)/6<rho v 2 := by
  let w := keepFive v
  have wp (i : Fin 5) : 0<w i := vp _
  have wo : Antitone w := fun _ _ p=>ord p
  have s : (21:ℝ)/25<fiveDirectConstant := by
    have t : (103:ℝ)/25<Real.sqrt 17 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    unfold fiveDirectConstant
    linarith only [t]
  have yw := universal_y_positive (by decide : 2<5) w wp
  have low := (lt_div_iff₀ yw).mp (s.trans (five w wp))
  have xd := prefix_subgame (n:=6) (r:=5) (a:=1) (k:=2) (by decide) rfl finSumFinEquiv v vp
  change x w 2≤_ at xd
  have mean := appended_mean_upper (n:=5) (k:=2) (by decide) (by decide) v vp
  change y v 2≤y w 2+((2:ℝ)+1)*v 5 at mean
  have tail : (∑j : Fin 3,w (j.natAdd 2))≤x w 2 := by
    apply x_lower_of_orientation (by decide) w wp 1 (by simp [Orthogonal,Parseval])
    intro I hi
    exact pca_tail_floor (k:=2) (m:=3) w wp wo 1 (by simp [Orthogonal,Parseval]) I hi
  rw [Fin.sum_univ_three] at tail
  change v 2+v 3+v 4≤x w 2 at tail
  have tailY := tail.trans (VolumePaper.Diffuse.x_le_volume_mean (by decide) w wp)
  have y0 := universal_y_positive (by decide : 2<6) v vp
  apply (lt_div_iff₀ y0).mpr
  linarith only [low,xd,mean,tailY,tiny,mass]

#print axioms six_thin_last
end
end VolumePaper.PairEnd.SixExplicitCore
