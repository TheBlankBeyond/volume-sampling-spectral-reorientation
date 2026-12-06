import VolumePaper.PairEndDirectDust

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.Diffuse
open scoped BigOperators Classical
noncomputable section

/-- Joint four-atom upper normalizer of the strengthened direct certificate,
in the actual dimension, including an empty diffuse remainder. -/
theorem direct_normalized_dust_upper {n : ℕ} (hn : 4≤n) (v : Fin n → ℝ)
    (vp : ∀i,0<v i) (p : Fin 4 ↪ Fin n)
    (mass : v (p 2)+v (p 3)+(∑j∈(((univ.erase (p 0)).erase (p 1)).erase (p 2)).erase (p 3),v j)=1) :
    let b := v (p 1)
    let h := b/v (p 0)
    let A := v (p 2)
    let B := v (p 3)
    let R := 1-A-B
    let U := (1-A^2-B^2)/2
    let V := A*B*R+(A+B)*R^2/2+R^3/6
    y v 2≤3*(b*(b+U)+h*(b*U+V))/(b*(b+1)+h*(b+U)) := by
  let a := v (p 0)
  let b := v (p 1)
  let A := v (p 2)
  let B := v (p 3)
  let s := (((univ.erase (p 0)).erase (p 1)).erase (p 2)).erase (p 3)
  let R := ∑j∈s,v j
  let U := (1-A^2-B^2)/2
  let V := A*B*R+(A+B)*R^2/2+R^3/6
  have ap : 0<a := vp _
  have bp : 0<b := vp _
  have Ap : 0<A := vp _
  have Bp : 0<B := vp _
  have rp : 0≤R := sum_nonneg (fun j _ => (vp j).le)
  have atoms : A+B+R=1 := mass
  have rest : 1-A-B=R := by linarith
  have uu : U=A*B+(A+B)*R+R^2/2 := by
    dsimp [U]
    rw [show (1:ℝ)=(A+B+R)^2 by rw [atoms];norm_num]
    ring
  have up : 0<U := by rw [uu]; positivity
  have low := direct_dust_upper hn v vp p
  let c := a+b+A+B
  let d := a*b+(a+b)*(A+B)+A*B
  let e := a*b*(A+B)+(a+b)*A*B
  change y v 2≤3*(e+d*R+c*R^2/2+R^3/6)/(d+c*R+R^2/2) at low
  change y v 2≤3*(b*(b+U)+(b/a)*(b*U+(A*B*(1-A-B)+(A+B)*(1-A-B)^2/2+(1-A-B)^3/6)))/
    (b*(b+1)+(b/a)*(b+U))
  rw [rest]
  apply low.trans_eq
  have num : e+d*R+c*R^2/2+R^3/6=a*b+(a+b)*U+V := by
    dsimp [e,d,c,V]
    rw [uu]
    nlinarith only [congrArg (fun z => a*b*z) atoms]
  have den : d+c*R+R^2/2=a*b+a+b+U := by
    dsimp [d,c];rw [uu]
    nlinarith only [congrArg (fun z => (a+b)*z) atoms]
  rw [num,den]
  apply (div_eq_div_iff (by positivity : a*b+a+b+U≠0) (by positivity)).mpr
  field_simp [ap.ne']
  ring

end
end VolumePaper.PairEnd

