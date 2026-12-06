import VolumePaper.PairEndDirectRelative
import VolumePaper.PairEndDirectTwoCorrection

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.Diffuse
open scoped BigOperators Classical
noncomputable section

/-- The two leading eigenvalues are left unequal in this exact DPP saving.
The tail following both heads is normalized to mass one. -/
theorem terminal_exact_mean_saving (a b u t : ℝ) (bp : 54≤b) (o : b≤a)
    (u0 : 0≤u) (u1 : u≤1/2) (t0 : 0≤t) (tu : t≤u/3) :
    let h := b/a
    let y := 3*((b+u)*a+(b*u+t))/((b+1)*a+(b+u))
    (28/25)*(1+h)<(7/9)*b*(3-y) := by
  let h := b/a
  let y := 3*((b+u)*a+(b*u+t))/((b+1)*a+(b+u))
  have bp' : 0<b := by linarith only [bp]
  have ap : 0<a := bp'.trans_le o
  have h0 : 0≤h := div_nonneg bp'.le ap.le
  have h1 : h≤1 := (div_le_one ap).mpr o
  have yh : 0<1+h := by linarith only [h0]
  let D := 1+(1+h)/b+h*u/b^2
  have Dp : 0<D := by dsimp [D]; positivity
  have str : D≤1+2/54+1/(2*(54:ℝ)^2) := by
    have b2 : 54^2≤b^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr bp) (show 0≤b+54 by linarith only [bp])]
    have first : (1+h)/b≤(2:ℝ)/54 :=
      (div_le_div_of_nonneg_right (by linarith only [h1]) bp'.le).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) bp)
    have second : h*u/b^2≤(1/2:ℝ)/(54:ℝ)^2 :=
      (div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_right h1 u0).trans (by simpa using u1)) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) b2)
    dsimp [D]
    linarith only [first,second]
  have deq : a*b*D=(b+1)*a+(b+u) := by
    dsimp [D,h]; field_simp [ap.ne',bp'.ne']; ring
  have calcY : (7/9)*b*(3-y)=(7/3)*((1+h)*(1-u)+(h/b)*(u-t))/D := by
    dsimp only [y]
    rw [←deq]
    dsimp [h,D] at *
    field_simp [ap.ne',bp'.ne',Dp.ne']
    ring
  change (28/25)*(1+h)<(7/9)*b*(3-y)
  rw [calcY,lt_div_iff₀ Dp]
  have diff : 0≤(h/b)*(u-t) :=
    mul_nonneg (div_nonneg h0 bp'.le) (by linarith only [u0,tu])
  nlinarith only [diff,mul_le_mul_of_nonneg_left (show 1/2≤1-u by linarith only [u1]) yh.le,
    mul_le_mul_of_nonneg_right str yh.le,yh]

/-- Exact physical mean saving for arbitrary unequal leading coordinates,
using only nonnegative tail weights of normalized mass one. -/
theorem terminal_physical_mean_saving {n : ℕ} (v : Fin n→ℝ) (vp : ∀ i,0<v i)
    (i j : Fin n) (ne : i≠j) (mass : ∑ k∈(univ.erase i).erase j,v k=1)
    (b : 54≤v j) (o : v j≤v i) :
    (28/25)*(1+v j/v i)<(7/9)*v j*(3-y v 2) := by
  let r := univ.erase i
  let s := r.erase j
  let a := v i
  let b' := v j
  let u := espOn v s 2
  let t := espOn v s 3
  have u0 : 0≤u := sum_nonneg (fun _ _ => prod_nonneg (fun q _ => (vp q).le))
  have t0 : 0≤t := sum_nonneg (fun _ _ => prod_nonneg (fun q _ => (vp q).le))
  have u1 : u≤1/2 := by
    have e := esp_two_moment v s
    rw [mass] at e
    nlinarith only [e,sum_nonneg (s:=s) (fun i _ => sq_nonneg (v i))]
  have one : espOn v s 1=1 := by simpa [espOn,powersetCard_one] using mass
  have tu : t≤u/3 := by
    have e := esp_count v (fun i => (vp i).le) s 2
    norm_num at e
    change 3*t≤(∑ x∈s,v x)*u at e
    rw [mass,one_mul] at e
    linarith only [e]
  have hj : j∈r := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
  have split (k : ℕ) : espOn v r (k+1)=espOn v s (k+1)+b'*espOn v s k := by
    simpa only [insert_erase hj] using esp_insert v (notMem_erase j r) k
  have outer (k : ℕ) : elementary v (k+1)=espOn v r (k+1)+a*espOn v r k := by
    simpa only [insert_erase (mem_univ i)] using esp_insert v (notMem_erase i univ) k
  have f1 : espOn v r 1=b'+1 := by rw [split 0,one,show espOn v s 0=1 by simp [espOn]]; ring
  have f2 : espOn v r 2=b'+u := by rw [split 1,one]; dsimp [u]; ring
  have f3 : espOn v r 3=b'*u+t := by rw [split 2]; dsimp [u,t]; ring
  have e2 : elementary v 2=(b'+1)*a+(b'+u) := by rw [outer 1,f2,f1]; ring
  have e3 : elementary v 3=(b'+u)*a+(b'*u+t) := by rw [outer 2,f3,f2]; ring
  have yh : y v 2=3*((b'+u)*a+(b'*u+t))/((b'+1)*a+(b'+u)) := by
    rw [y,e2,e3]
    norm_num
  rw [yh]
  exact terminal_exact_mean_saving a b' u t b o u0 u1 t0 tu

#print axioms terminal_physical_mean_saving
end
end VolumePaper.PairEnd
