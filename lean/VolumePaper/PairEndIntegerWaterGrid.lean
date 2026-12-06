import VolumePaper.PairEndFiniteFiveMoments

namespace VolumePaper.PairEnd.DirectCover.FiniteCompact

structure WaterGrid where
  scale : ℤ
  x : ℤ
  j : ℤ
  f : ℤ
  t : ℤ

def integerWaterGrid (d : ℕ) (a j f : ℤ) : WaterGrid :=
  let n : ℤ := d
  let k := n+3
  let l := n+2
  let m := n+1
  let X := max (max (max a j) f*k) S
  let J := max (max j f*(k*l)) (S*k-X)
  let F := max (f*(k*l*m)) (S*k*l-X*l-J)
  let T := S*k*l*m-X*l*m-J*m-F
  ⟨S*k*l*m*n,X*l*m*n,J*m*n,F*n,T⟩

private theorem max_grid (a z k : ℤ) (hp : 0<k) :
    max (ratUnit a) ((z:ℚ)/((S:ℚ)*k))=((max (a*k) z:ℤ):ℚ)/((S:ℚ)*k) := by
  have k0 : (0:ℚ)<k := by exact_mod_cast hp
  have sk : (0:ℚ)<S := by norm_num [S]
  rw [Int.cast_max,Int.cast_mul,←max_div_div_right (mul_nonneg sk.le k0.le)]
  rw [ratUnit,mul_div_mul_right _ _ k0.ne']

private theorem max_unit (a j : ℤ) : max (ratUnit a) (ratUnit j)=ratUnit (max a j) := by
  simp [ratUnit,max_div_div_right (show (0:ℚ)≤S by norm_num [S])]

theorem integer_water_coordinates (d : ℕ) (pos : 0<d) (a j f : ℤ) :
    let g := integerWaterGrid d a j f
    let x := max (max (max (ratUnit a) (ratUnit j)) (ratUnit f)) (1/((d:ℚ)+3))
    let y := max (max (ratUnit j) (ratUnit f)) ((1-x)/((d:ℚ)+2))
    let z := max (ratUnit f) ((1-x-y)/((d:ℚ)+1))
    let u := (1-x-y-z)/(d:ℚ)
    0<g.scale ∧ x=(g.x:ℚ)/g.scale ∧ y=(g.j:ℚ)/g.scale ∧ z=(g.f:ℚ)/g.scale ∧ u=(g.t:ℚ)/g.scale := by
  let n : ℤ := d
  let k := n+3
  let l := n+2
  let m := n+1
  let A := max (max a j) f
  let B := max j f
  let X := max (A*k) S
  let J := max (B*(k*l)) (S*k-X)
  let F := max (f*(k*l*m)) (S*k*l-X*l-J)
  have sp : (0:ℤ)<S := by decide
  have np : 0<n := by dsimp only [n];exact_mod_cast pos
  have kp : 0<k := by dsimp [k];omega
  have lp : 0<l := by dsimp [l];omega
  have mp : 0<m := by dsimp [m];omega
  have ks : (0:ℚ)<k := by exact_mod_cast kp
  have ls : (0:ℚ)<l := by exact_mod_cast lp
  have ms : (0:ℚ)<m := by exact_mod_cast mp
  have ns : (0:ℚ)<n := by exact_mod_cast np
  have ss : (0:ℚ)<S := by exact_mod_cast sp
  let x := max (ratUnit A) (1/(k:ℚ))
  let y := max (ratUnit B) ((1-x)/(l:ℚ))
  let z := max (ratUnit f) ((1-x-y)/(m:ℚ))
  have ex : x=(X:ℚ)/((S:ℚ)*k) := by
    unfold x
    rw [show (1:ℚ)/k=(S:ℚ)/(S*k) by field_simp]
    exact max_grid A S k kp
  have ey : y=(J:ℚ)/((S:ℚ)*k*l) := by
    unfold y
    rw [ex,show (1-(X:ℚ)/(S*k))/l=((S*k-X:ℤ):ℚ)/((S:ℚ)*(k*l:ℤ)) by push_cast;field_simp <;> ring]
    have e := max_grid B (S*k-X) (k*l) (mul_pos kp lp)
    change _=((J:ℚ)/((S:ℚ)*(k*l:ℤ))) at e
    simpa only [Int.cast_mul,mul_assoc] using e
  have ez : z=(F:ℚ)/((S:ℚ)*k*l*m) := by
    unfold z
    rw [ex,ey,show (1-(X:ℚ)/(S*k)-(J:ℚ)/(S*k*l))/m=((S*k*l-X*l-J:ℤ):ℚ)/((S:ℚ)*(k*l*m:ℤ)) by push_cast;field_simp <;> ring]
    have e := max_grid f (S*k*l-X*l-J) (k*l*m) (mul_pos (mul_pos kp lp) mp)
    change _=((F:ℚ)/((S:ℚ)*(k*l*m:ℤ))) at e
    simpa only [Int.cast_mul,mul_assoc] using e
  simp only [max_unit]
  change 0<S*k*l*m*n ∧ max (ratUnit A) (1/((d:ℚ)+3))=_ ∧ _ ∧ _ ∧ _
  have kk : (d:ℚ)+3=(k:ℚ) := by simp [k,n]
  have ll : (d:ℚ)+2=(l:ℚ) := by simp [l,n]
  have mm : (d:ℚ)+1=(m:ℚ) := by simp [m,n]
  rw [kk,ll,mm]
  change 0<S*k*l*m*n ∧ x=((X*l*m*n:ℤ):ℚ)/((S*k*l*m*n:ℤ):ℚ) ∧ y=((J*m*n:ℤ):ℚ)/((S*k*l*m*n:ℤ):ℚ) ∧
    z=((F*n:ℤ):ℚ)/((S*k*l*m*n:ℤ):ℚ) ∧ (1-x-y-z)/(n:ℚ)=((S*k*l*m-X*l*m-J*m-F:ℤ):ℚ)/((S*k*l*m*n:ℤ):ℚ)
  refine ⟨by positivity,?_,?_,?_,?_⟩
  all_goals simp only [ex,ey,ez] <;> push_cast <;> field_simp <;> ring

end VolumePaper.PairEnd.DirectCover.FiniteCompact
