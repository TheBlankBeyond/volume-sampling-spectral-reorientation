import VolumePaper.PairEndDirectSoulesOrbit

namespace VolumePaper.PairEnd
open Finset
open scoped BigOperators Classical
noncomputable section

/-- Two orthogonal directions in a weighted Euclidean space use at most
unit squared projection of any one distinguished coordinate. -/
theorem two_weighted_directions {n : ℕ} (v m d : Fin n → ℝ) (vp : ∀j,0≤v j)
    (k : Fin n) (H Q : ℝ) (hp : 0<H) (qp : 0<Q)
    (mm : (∑j,v j*(m j)^2)=H) (dd : (∑j,v j*(d j)^2)=Q)
    (orth : (∑j,v j*m j*d j)=0) :
    v k*((m k)^2/H+(d k)^2/Q)≤1 := by
  let a := m k/H
  let b := d k/Q
  let P := (m k)^2/H+(d k)^2/Q
  have vv : a*m k+b*d k=P := by dsimp [a,b,P];ring
  have expand j : v j*(a*m j+b*d j)^2=
      a^2*(v j*(m j)^2)+2*a*b*(v j*m j*d j)+b^2*(v j*(d j)^2) := by ring
  have total : (∑j,v j*(a*m j+b*d j)^2)=P := by
    simp_rw [expand,sum_add_distrib,←mul_sum,mm,dd,orth]
    dsimp [a,b,P];field_simp [hp.ne',qp.ne'];ring
  have single := single_le_sum (s:=univ) (fun j _ => mul_nonneg (vp j) (sq_nonneg (a*m j+b*d j))) (mem_univ k)
  rw [total,vv] at single
  change v k*P≤1
  by_cases zero : P=0
  · simp [zero]
  have pos : 0<P := lt_of_le_of_ne (by dsimp [P];positivity) (Ne.symm zero)
  exact (mul_le_mul_iff_of_pos_right pos).mp (by nlinarith only [single])

/-- The two tail Rayleigh estimates needed by the strengthened binary
protector. The bound on a single direction retains its second-axis fraction. -/
theorem binary_rayleigh_bounds {n : ℕ} (v m d : Fin n → ℝ) (vp : ∀j,0≤v j) (k : Fin n)
    (A H Q : ℝ) (hp : 0<H) (qp : 0<Q) (order : A≤v k) (cap : ∀j,j≠k → v j≤A)
    (mm : (∑j,v j*(m j)^2)=H) (dd : (∑j,v j*(d j)^2)=Q) (orth : (∑j,v j*m j*d j)=0) :
    let E := (∑j,(v j)^2*(d j)^2)/Q
    let F := (∑j,(v j)^2*(m j)^2)/H
    E≤A+(v k-A)*(v k*(d k)^2/Q) ∧ E+F≤v k+A := by
  have one (z : Fin n → ℝ) (M : ℝ) (mp : 0<M) (norm : (∑j,v j*(z j)^2)=M) :
      (∑j,(v j)^2*(z j)^2)/M≤A+(v k-A)*(v k*(z k)^2/M) := by
    have term j : (v j)^2*(z j)^2≤A*(v j*(z j)^2)+(if k=j then (v k-A)*v k*(z k)^2 else 0) := by
      split_ifs with eq
      · subst j;ring_nf;exact le_rfl
      · nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr (cap j (Ne.symm eq))) (vp j)) (sq_nonneg (z j))]
    have cmp := sum_le_sum (s:=univ) (fun j _ => term j)
    simp only [sum_add_distrib,←mul_sum,norm,sum_ite_eq,mem_univ,if_true] at cmp
    rw [←mul_div_assoc,add_div',div_le_div_iff_of_pos_right mp]
    · linarith only [cmp]
    · exact mp.ne'
  have hi := two_weighted_directions v m d vp k H Q hp qp mm dd orth
  have h1 := one d Q qp dd
  have h2 := one m H hp mm
  refine ⟨h1,?_⟩
  simp only [mul_add,←mul_div_assoc] at hi
  nlinarith only [h1,h2,mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr order)]

/-- Final two-direction comparison in original unit-tail residual units. -/
theorem soules_rayleigh_merit {a b A H E F δ R : ℝ} (ap : 0<a) (ba : b≤a) (ab : A≤b)
    (half : 1/2≤H) (upper : H≤1+b) (delta : δ≤1)
    (first : E≤A+(b-A)*δ) (both : E+F≤b+A)
    (pay : R=a+b+1-(E+(a^2+F*H)/(a+H))) :
    1+(a-A)/(2*a+1)+a/(a+1+b)*(b-A)*(1-δ)≤R := by
  have hp : 0<H := by linarith
  have pos : 0<a+H := by positivity
  have top : 0<a+1+b := by linarith
  have base : 1+(a-A)*H/(a+H)+a*(b-E)/(a+H)≤R := by
    rw [pay];field_simp [pos.ne']
    nlinarith only [mul_le_mul_of_nonneg_right both hp.le]
  apply le_trans _ base
  have gain : (a-A)/(2*a+1)≤(a-A)*H/(a+H) := by
    rw [div_le_div_iff₀ (by positivity) pos]
    nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr (ab.trans ba)) ap.le) (show 0≤2*H-1 by linarith)]
  have angle : (b-A)*(1-δ)≤b-E := by nlinarith only [first]
  have gp := mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr delta)
  have ag : a/(a+1+b)≤a/(a+H) := div_le_div_of_nonneg_left ap.le pos (by linarith)
  have cc := (mul_le_mul_of_nonneg_right ag gp).trans (mul_le_mul_of_nonneg_left angle (div_nonneg ap.le pos.le))
  rw [show a*(b-E)/(a+H)=a/(a+H)*(b-E) by ring,mul_assoc (a/(a+1+b)) (b-A)]
  exact add_le_add (add_le_add le_rfl gain) cc

end
end VolumePaper.PairEnd

