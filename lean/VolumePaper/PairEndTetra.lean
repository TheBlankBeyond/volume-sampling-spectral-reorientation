import VolumePaper.PairEndAtoms

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
set_option maxHeartbeats 1200000

/-- A tetrahedral Parseval frame with unequal row replication proportions
strictly protects each cross-group pair for every repeated rank-three profile
in the central range, including the equal triple. -/
theorem repeated_three_atom_core {A v : ℝ} (hA : 0<A) (hv : 0<v)
    (hr : v≤4*A) (hs : 2*A+v=1) :
    ∃ (U : RMat 4 3) (p : Fin 4 → ℝ), Parseval U ∧
      (∀ i, 0<p i) ∧ (∑i,p i)=1 ∧ ∀ i j : Fin 4, i≠j →
      let C := fun i j => v*(U i 0*U j 0)+A*(U i 1*U j 1+U i 2*U j 2)
      let M := C i i*C j j-(C i j)^2
      0<M ∧ 2/3 < (A^2+2*A*v)*(p i*C j j+p j*C i i)/M := by
  let x := (Real.sqrt 12)⁻¹
  let y := (Real.sqrt 2)⁻¹
  let z := (Real.sqrt 6)⁻¹
  let U : RMat 4 3 := fun i j =>
    if j=0 then (if i=0 then 3*x else -x)
    else if j=1 then (if i=1 then y else if i=2 then -y else 0)
    else if i=0 then 0 else if i=3 then -2*z else z
  have xx : x^2=1/12 := by norm_num [x,inv_pow,Real.sq_sqrt]
  have yy : y^2=1/2 := by norm_num [y,inv_pow,Real.sq_sqrt]
  have zz : z^2=1/6 := by norm_num [z,inv_pow,Real.sq_sqrt]
  have pU : Parseval U := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp +decide [U,Matrix.mul_apply,transpose_apply,Fin.sum_univ_four,Matrix.one_apply] <;>
      ring_nf
    all_goals simp only [xx,yy,zz] <;> norm_num
  let d := 3*v/4
  let h := (8*A+v)/12
  let C (i j : Fin 4) := v*(U i 0*U j 0)+A*(U i 1*U j 1+U i 2*U j 2)
  have diag (i : Fin 4) : C i i = if i=0 then d else h := by
    fin_cases i <;> simp +decide [U,C,d,h] <;> ring_nf <;> simp only [xx,yy,zz] <;> ring
  have cross (i j : Fin 4) (hij : i≠j) :
      C i j = if i=0 ∨ j=0 then -v/4 else (v-4*A)/12 := by
    fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) |
      (simp +decide [U,C] <;> ring_nf <;> simp only [xx,yy,zz] <;> ring)
  let P := v*(10*A-v)/(4*A*(4*A+5*v))
  let R := (1-P)/3
  let p (i : Fin 4) := if i=0 then P else R
  let M := A*v/2
  let N := A*(2*A+v)/6
  let e := A^2+2*A*v
  let D := 12*A*(2*A+v)*(4*A+5*v)
  let excess := v*(32*A^2-7*A*v+2*v^2)/D
  have hP : 0<P := div_pos (mul_pos hv (by linarith)) (by positivity)
  have hR : 0<R := by
    have hNP : 1-P=(v+2*A)*(v+8*A)/(4*A*(4*A+5*v)) := by
      dsimp [P]; field_simp; ring
    dsimp [R]; rw [hNP]; positivity
  have hM : 0<M := by dsimp [M]; positivity
  have hN : 0<N := by dsimp [N]; positivity
  have hd : 0<D := by dsimp [D]; positivity
  have hquad : 0<32*A^2-7*A*v+2*v^2 := by
    nlinarith only [mul_nonneg hA.le (sub_nonneg.mpr hr),sq_pos_of_pos hA,sq_nonneg v]
  have hx : 0<excess := div_pos (mul_pos hv hquad) hd
  have hK₁ : e/(2*A+v)*(P*h+R*d)/M=2/3+excess := by
    dsimp [e,P,h,R,d,M,excess,D]
    field_simp
    ring
  have hK₂ : e/(2*A+v)*(R*h+R*h)/N=2/3+excess := by
    dsimp [e,P,h,R,N,excess,D]
    field_simp
    ring
  rw [hs,div_one] at hK₁ hK₂
  have h₁ : 2/3<e*(P*h+R*d)/M := by linarith only [hx,hK₁]
  have h₂ : 2/3<e*(R*h+R*h)/N := by linarith only [hx,hK₂]
  refine ⟨U,p,pU,fun i => by by_cases hh : i=0 <;> simp [p,hh,hP,hR],?_,?_⟩
  · simp [p,Fin.sum_univ_four,R]; ring
  · intro i j hij
    dsimp only
    change 0<C i i*C j j-(C i j)^2 ∧ 2/3<e*(p i*C j j+p j*C i i)/(C i i*C j j-(C i j)^2)
    rw [diag i,diag j,cross i j hij]
    have m₁ : d*h-(-v/4)^2=M := by dsimp [d,h,M]; ring
    have m₂ : h*h-((v-4*A)/12)^2=N := by dsimp [h,N]; ring
    by_cases hi : i=0
    · have hj : j≠0 := fun hh => hij (hi.trans hh.symm)
      simpa [hi,hj,p,m₁] using And.intro hM h₁
    · by_cases hj : j=0
      · simpa [hi,hj,p,mul_comm h d,add_comm (R*d) (P*h),m₁] using And.intro hM h₁
      · simpa [hi,hj,p,m₂] using And.intro hN h₂

end VolumePaper.PairEnd

