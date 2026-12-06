import VolumePaper.MultiEndUniformWeight
import VolumePaper.MultiEndQualitativeReduction

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators

/-- Every bounded performance scale gives bounded normalized tail mass
and a strictly positive lower performance bound on that scale. -/
theorem normalized_physical_localization {A : ℝ} (ap : 0<A) :
    ∃ M D : ℝ,0<M ∧ 0<D ∧ ∃d : ℕ,∀ k m : ℕ,d≤min k m →
      ∀v : Fin (k+m)→ℝ,(∀j,0<v j) → Antitone v → elementary v (k+1)=elementary v k →
      Real.sqrt (min k m:ℕ)*rho v k≤A →
      (∑j : Fin m,v (j.natAdd k))≤M ∧
        (∑j : Fin m,v (j.natAdd k))≤D*(Real.sqrt (min k m:ℕ)*rho v k) := by
  obtain ⟨C,cp,d,screen⟩ := uniform_tail_weight (show 0<2*A by positivity)
  let M := C*(1+2*A)
  have mp : 0<M := by dsimp only [M]; positivity
  let D := 4*C*(2*M+3)
  have dp : 0<D := by dsimp only [D]; positivity
  obtain ⟨d₀,large⟩ := exists_nat_gt ((8*A*(M+1))^2+1)
  refine ⟨2*M,D,by positivity,dp,max d d₀,?_⟩
  intro k m cut v vp hs norm afford
  let b := min k m
  have bd : d₀≤b := by dsimp only [b]; omega
  have high : (d₀:ℝ)≤b := by exact_mod_cast bd
  have bp : 0<b := by exact_mod_cast (show (0:ℝ)<b by linarith only [high,large,sq_nonneg (8*A*(M+1))])
  have hk : 0<k := by dsimp only [b] at bp; omega
  have hm : 0<m := by dsimp only [b] at bp; omega
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have br : (0:ℝ)<b := by exact_mod_cast bp
  have sn := Real.sqrt_pos.mpr br
  have one : 1≤Real.sqrt (b:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast bp)
  let H := x v k
  let W := tailWeight v
  let a := v ⟨k,by omega⟩
  let q := H/(k:ℝ)
  let E := q*Real.sqrt b
  let R := Real.sqrt (b:ℝ)*rho v k
  have hn : 0≤H := universal_x_nonnegative (by omega) v vp
  have qn : 0≤q := div_nonneg hn kp.le
  have ap' : 0<a := vp _
  have eqH : H=q*k := (div_mul_cancel₀ _ kp.ne').symm
  have ek := universal_elementary_positive (by omega : k≤k+m) v vp
  have den : y v k=(k+1:ℝ) := by simp [y,norm,ek.ne']
  have Rpos : 0≤R := mul_nonneg sn.le (by rw [rho,den]; positivity)
  have eqR : R*((k:ℝ)+1)=Real.sqrt b*H := by
    dsimp only [R,rho]
    rw [den,mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have ratio : E≤2*R := by
    have ge : 1≤(k:ℝ) := by exact_mod_cast hk
    have eq : E*k=R*((k:ℝ)+1) := by
      rw [eqR,eqH]
      dsimp only [E]
      ring
    apply le_of_mul_le_mul_right (a:=(k:ℝ)) _ kp
    linarith only [eq,mul_le_mul_of_nonneg_left ge Rpos]
  change R≤A at afford
  have affordable : q≤2*A/Real.sqrt b := (le_div_iff₀ sn).mpr (ratio.trans (by linarith only [afford]))
  have upper := screen k m hm (by omega) v vp hs norm affordable
  change W≤C*(min 1 a+E) at upper
  have wM : W≤M := upper.trans (mul_le_mul_of_nonneg_left
    (show min 1 a+E≤1+2*A by linarith only [min_le_left 1 a,ratio,afford]) cp.le)
  have top := first_tail_budget hk hm v vp hs norm
  change (k+1:ℝ)*a≤H*(W*(1+a)+1) at top
  have small : q*(M+1)≤1/4 := by
    have root : 8*A*(M+1)≤Real.sqrt (b:ℝ) :=
      (Real.le_sqrt (by positivity) br.le).mpr (by linarith only [large,high])
    have e := mul_le_mul_of_nonneg_right affordable (show 0≤M+1 by positivity)
    apply e.trans
    rw [div_mul_eq_mul_div,div_le_iff₀ sn]
    linarith only [root]
  have cap : a≤2*q*(M+1) := by
    have p := mul_le_mul_of_nonneg_right wM (show 0≤1+a by positivity)
    have t : (k:ℝ)*a≤H*(M*(1+a)+1) := by
      have bigger := mul_le_mul_of_nonneg_left (add_le_add p (le_refl 1)) hn
      linarith only [top,bigger,ap']
    have bound : a≤q*(M*(1+a)+1) := by
      apply le_of_mul_le_mul_left (a:=(k:ℝ)) _ kp
      rw [eqH] at t
      linarith only [t]
    have qa : q*M≤1/2 := by linarith only [small,qn]
    nlinarith only [bound,mul_le_mul_of_nonneg_right qa ap'.le]
  have aa : a≤1 := by nlinarith only [cap,small]
  have comp := (tail_weight_comparison hm v vp hs).2.2
  change (∑j : Fin m,v (j.natAdd k))≤(1+a)*W at comp
  have wn := (tail_weight_comparison hm v vp hs).1.le
  change 0≤W at wn
  have sum := comp.trans (mul_le_mul_of_nonneg_right (show 1+a≤2 by linarith only [aa]) wn)
  have qe : q≤E := le_mul_of_one_le_right qn one
  have body : W≤C*((2*M+3)*E) := by
    apply upper.trans (mul_le_mul_of_nonneg_left _ cp.le)
    nlinarith only [min_le_right 1 a,cap,qe,mul_le_mul_of_nonneg_right qe mp.le]
  refine ⟨sum.trans (mul_le_mul_of_nonneg_left wM (by norm_num)),?_⟩
  change (∑j : Fin m,v (j.natAdd k))≤D*R
  have last := mul_le_mul_of_nonneg_left ratio (show 0≤2*C*(2*M+3) by positivity)
  dsimp only [D]
  nlinarith only [sum,body,last]

#print axioms normalized_physical_localization
end VolumePaper.MultiEnd

