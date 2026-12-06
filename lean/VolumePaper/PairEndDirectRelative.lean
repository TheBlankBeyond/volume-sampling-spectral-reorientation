import VolumePaper.PairEndDirectDustEndpoint

namespace VolumePaper.PairEnd
open Finset VolumePaper.Model VolumePaper.Diffuse
open scoped BigOperators Classical
noncomputable section

theorem third_symmetric_moment {n : ℕ} (w : Fin n → ℝ) (s : Finset (Fin n)) :
    6*espOn w s 3=(∑i∈s,w i)^3-3*(∑i∈s,w i)*(∑i∈s,(w i)^2)+2*∑i∈s,(w i)^3 := by
  induction s using Finset.induction_on with
  | empty => simp [espOn,powersetCard_eq_empty.mpr (show (∅ : Finset (Fin n)).card<3 by simp)]
  | insert i s hi ih =>
    rw [esp_insert w hi 2,sum_insert hi,sum_insert hi,sum_insert hi]
    nlinarith only [ih,congrArg (fun z => 3*w i*z) (esp_two_moment w s)]

/-- Sharp dimension-free Newton comparison on the actual truncated suffix. -/
theorem strengthened_suffix_newton {n : ℕ} (w : Fin n → ℝ) (s : Finset (Fin n)) :
    3*(∑i∈s,w i)*espOn w s 3≤2*(espOn w s 2)^2 := by
  let P := ∑i∈s,w i
  let Q := ∑i∈s,(w i)^2
  let R := ∑i∈s,(w i)^3
  have each (i) (hi : i∈s) : 2*P*w i≤P^2+Q := by
    have sq : (w i)^2≤Q := single_le_sum (fun j _ => sq_nonneg _) hi
    nlinarith only [sq_nonneg (P-w i),sq]
  have sum := sum_le_sum (s:=s) (fun i hi => mul_le_mul_of_nonneg_right (each i hi) (sq_nonneg (w i)))
  simp_rw [mul_assoc (2*P),←pow_succ'] at sum
  rw [←mul_sum,←mul_sum] at sum
  change 2*P*R≤(P^2+Q)*Q at sum
  have two := esp_two_moment w s
  have three := third_symmetric_moment w s
  change 2*espOn w s 2=P^2-Q at two
  change 6*espOn w s 3=P^3-3*P*Q+2*R at three
  change 3*P*espOn w s 3≤2*(espOn w s 2)^2
  nlinarith only [sum,congrArg (fun z => z^2) two,congrArg (fun z => P*z) three]

/-- The relative mean comparison at the precise spectral point. The two
positive scalar normalizers have the minimum used by the original checker. -/
theorem physical_relative_pair_mean {n : ℕ} (v : Fin n → ℝ) (vp : ∀i,0<v i)
    (i j : Fin n) (ne : i≠j) (mass : (∑k∈(univ.erase i).erase j,v k)=1) :
    let s := (univ.erase i).erase j
    let a := v i
    let b := v j
    let u := espOn v s 2
    let t := espOn v s 3
    let L := (b+u)/(a*(1+b))
    y v 2≤3*(b+u)/(1+b)*
      min ((1+2*L/3)/(1+L)) ((1+(b*u+t)/(a*(b+u)))/(1+L)) := by
  let r := univ.erase i
  let s := r.erase j
  let a := v i
  let b := v j
  let u := espOn v s 2
  let t := espOn v s 3
  let L := (b+u)/(a*(1+b))
  have ap : 0<a := vp _
  have bp : 0<b := vp _
  have up : 0≤u := sum_nonneg (fun _ _ => prod_nonneg (fun j _ => (vp j).le))
  have lp : 0<L := div_pos (by positivity) (by positivity)
  have one : espOn v s 1=1 := by
    rw [show espOn v s 1=(∑k∈s,v k) by simp [espOn,powersetCard_one]]
    exact mass
  have zero : espOn v s 0=1 := by simp [espOn]
  have hj : j∈r := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have split (k : ℕ) : espOn v r (k+1)=espOn v s (k+1)+b*espOn v s k := by
    simpa only [insert_erase hj] using esp_insert v (notMem_erase j r) k
  have outer (k : ℕ) : elementary v (k+1)=espOn v r (k+1)+a*espOn v r k := by
    simpa only [insert_erase (mem_univ i)] using esp_insert v (notMem_erase i univ) k
  have f1 : espOn v r 1=b+1 := by rw [split 0,one,zero];ring
  have f2 : espOn v r 2=b+u := by rw [split 1,one];dsimp [u];ring
  have f3 : espOn v r 3=b*u+t := by rw [split 2];dsimp [u,t];ring
  have e2 : elementary v 2=(b+u)+a*(b+1) := by rw [outer 1,f2,f1]
  have e3 : elementary v 3=(b*u+t)+a*(b+u) := by rw [outer 2,f3,f2]
  have newton := strengthened_suffix_newton v r
  have r1 : (∑j∈r,v j)=b+1 := by simpa [espOn,powersetCard_one] using f1
  rw [r1,f3,f2] at newton
  have less : (b*u+t)/(a*(b+u))≤2*L/3 := by
    dsimp [L];field_simp [ap.ne',show b+u≠0 by positivity,show 1+b≠0 by positivity]
    nlinarith only [newton]
  have dd : 0<1+L := by positivity
  change y v 2≤3*(b+u)/(1+b)*min ((1+2*L/3)/(1+L)) ((1+(b*u+t)/(a*(b+u)))/(1+L))
  rw [min_eq_right (div_le_div_of_nonneg_right (add_le_add le_rfl less) dd.le)]
  apply le_of_eq
  simp only [y,e2,e3]
  dsimp [L]
  field_simp [ap.ne',show b+u≠0 by positivity,show 1+b≠0 by positivity,show b+u+a*(b+1)≠0 by positivity]
  ring

end
end VolumePaper.PairEnd

