import VolumePaper.PairEndFiniteEndpointSlabs
import VolumePaper.PairEndDirectCubic

namespace VolumePaper.PairEnd.FiniteEndpoint
open Finset
noncomputable section

theorem leaf_geometry {m : ℕ} {b : Box} {R k : ℚ} {A J : ℝ}
    (ok : pass m R b k=true) (box : inside b A J) :
    let d := bounds m b k
    let p : ℝ := binCount m
    0≤(d.g:ℝ) ∧ d.g≤max (max 0 ((1-A-2*J)/3)) (1-A-2*p*J) ∧
    (0:ℝ)≤d.bottom ∧ (d.bottom:ℝ)≤A+d.g ∧
    min 1 (A+min (p*J) ((1-A+2*J)/3))≤(d.top:ℝ) := by
  let p : ℝ := binCount m
  have a0 : (0:ℝ)≤b.a0 := by exact_mod_cast (of_decide_eq_true ok).1
  have gp : 0≤((bounds m b k).g:ℝ) := by
    change 0≤((max (max 0 ((1-b.a1-2*b.j1)/3)) (1-b.a1-2*(binCount m:ℚ)*b.j1):ℚ):ℝ)
    push_cast
    exact (le_max_left _ _).trans (le_max_left _ _)
  have dom : A+min (p*J) ((1-A+2*J)/3)≤(b.a1:ℝ)+p*b.j1 := by
    have t := mul_le_mul_of_nonneg_left box.2.2.2 (show 0≤p by positivity)
    linarith only [box.2.1,t,min_le_left (p*J) ((1-A+2*J)/3)]
  have dom' : A+min (p*J) ((1-A+2*J)/3)≤(b.a1:ℝ)+(1-b.a0+2*b.j1)/3 := by
    linarith only [box.1,box.2.1,box.2.2.2,min_le_right (p*J) ((1-A+2*J)/3)]
  refine ⟨gp,?_,?_,?_,?_⟩
  · change ((max (max 0 ((1-b.a1-2*b.j1)/3)) (1-b.a1-2*(binCount m:ℚ)*b.j1):ℚ):ℝ)≤_
    push_cast
    apply max_le
    · apply (max_le_max_left _ _).trans (le_max_left _ _)
      linarith only [box.2.1,box.2.2.2]
    · apply le_trans _ (le_max_right _ _)
      have t := mul_le_mul_of_nonneg_left box.2.2.2 (show 0≤p by positivity)
      change 1-(b.a1:ℝ)-2*p*b.j1≤1-A-2*p*J
      linarith only [box.2.1,t]
  · change (0:ℝ)≤((b.a0+(bounds m b k).g:ℚ):ℝ)
    push_cast; exact add_nonneg a0 gp
  · change ((b.a0+(bounds m b k).g:ℚ):ℝ)≤_
    push_cast; exact add_le_add_left box.1 _
  · change _≤((min (min 1 (b.a1+(binCount m:ℚ)*b.j1)) (b.a1+(1-b.a0+2*b.j1)/3):ℚ):ℝ)
    push_cast
    exact le_min (le_min (min_le_left _ _) ((min_le_right _ _).trans dom)) ((min_le_right _ _).trans dom')

theorem leaf_eta_bounds {m : ℕ} {b : Box} {R k : ℚ} {A J z : ℝ} (Y : Fin 3 → ℝ)
    (ok : pass m R b k=true) (box : inside b A J)
    (sum : (∑i,Y i)=1+2*A) (cube : z^2*(z+1+2*A)=4*(Y 0*Y 1*Y 2))
    (Ybounds : ∀i,(bounds m b k).bottom≤Y i ∧ Y i≤(bounds m b k).top)
    (zlo : 1/3≤z) (base : (target m:ℝ)≤1+z) (zhi : z≤(1+2*A)/3) :
    (bounds m b k).etaLo≤1+z ∧ 1+z≤(bounds m b k).etaHi := by
  let d := bounds m b k
  have rp := of_decide_eq_true ok
  have a0 : (0:ℝ)≤b.a0 := by exact_mod_cast rp.1
  have lower : ((1/3:ℚ):ℝ)≤k := (Rat.cast_le.mpr rp.2.2.1)
  push_cast at lower
  have kp : (1:ℝ)/3≤k := lower
  have w : (d.weight:ℝ)= max (3*d.bottom:ℝ) (1+2*b.a0:ℝ) := by
    change ((max (3*d.bottom) (1+2*b.a0):ℚ):ℝ)=_
    push_cast
    rfl
  have lw : 3*(d.bottom:ℝ)≤d.weight := w ▸ le_max_left _ _
  have ws : (d.weight:ℝ)≤∑i,Y i := by
    rw [w]
    apply max_le
    · rw [Fin.sum_univ_three];linarith only [(Ybounds 0).1,(Ybounds 1).1,(Ybounds 2).1]
    · rw [sum];linarith only [box.1]
  have prod := three_load_product_floor Y (d.bottom:ℝ) (d.top:ℝ) (d.weight:ℝ)
    (leaf_geometry ok box).2.2.1 (fun i => (Ybounds i).1) (fun i => (Ybounds i).2) lw ws
  have pc : (d.product:ℝ)≤Y 0*Y 1*Y 2 := by
    let yl := max d.bottom (d.weight-2*d.top)
    let yh := min d.top (d.weight-2*d.bottom)
    change ((yl*yh*(d.weight-yl-yh):ℚ):ℝ)≤_
    dsimp only [yl,yh]; push_cast; exact prod
  have kz : (k:ℝ)≤z := by
    rcases rp.2.2.2.1 with eq|cmp
    · rw [eq];push_cast;exact zlo
    · have le : (k:ℝ)^2*(k+1+2*b.a1)≤4*(d.product:ℝ) := by exact_mod_cast cmp
      have mono : (k:ℝ)^2*(k+1+2*A)≤z^2*(z+1+2*A) := by
        rw [cube]
        nlinarith only [pc,le,mul_nonneg (sq_nonneg (k:ℝ)) (sub_nonneg.mpr box.2.1)]
      by_contra! gt
      have zp : 0<z := by linarith only [zlo]
      have sq : z^2<(k:ℝ)^2 := by nlinarith only [mul_pos (sub_pos.mpr gt) (show 0<(k:ℝ)+z by linarith only [kp,zp])]
      have p := mul_lt_mul_of_pos_right sq (show 0<z+1+2*A by linarith only [a0,box.1,zp])
      nlinarith only [p,mono,mul_nonneg (sq_nonneg (k:ℝ)) (sub_nonneg.mpr gt.le)]
  constructor
  · change ((max (target m) (1+k):ℚ):ℝ)≤1+z
    push_cast;exact max_le base (add_le_add_right kz 1)
  · change 1+z≤((1+(1+2*b.a1)/3:ℚ):ℝ)
    push_cast;linarith only [zhi,box.2.1]

end
end VolumePaper.PairEnd.FiniteEndpoint

