import VolumePaper.MultiEndUniversalAspect
import VolumePaper.MultiEndPrefixSummation

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

/-- After localization bounds W, the constants in the second pass are
absolute; the cutoff still depends on the bounded performance range. -/
theorem bounded_weight_refinement {A M : ℝ} (ap : 0<A) (mp : 0<M) :
    ∃d : ℕ,∀ k m : ℕ,d≤min k m → ∀v : Fin (k+m)→ℝ,(∀j,0<v j) → Antitone v →
      elementary v (k+1)=elementary v k → x v k/(k:ℝ)≤A/Real.sqrt (min k m:ℕ) →
      tailWeight v≤M → (∑j : Fin m,v (j.natAdd k))≤100000000*((x v k/k)*Real.sqrt (min k m:ℕ)) := by
  obtain ⟨d,cover⟩ := bounded_mass_prefix_cover ap mp
  obtain ⟨N,nlarge⟩ := exists_nat_gt (1024+(2*M+1)^2)
  have ncrit : 1024≤N := by exact_mod_cast (show (1024:ℝ)≤N by linarith only [nlarge,sq_nonneg (2*M+1)])
  have nr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have nroot := Real.sqrt_pos.mpr nr
  have select : 2*M+1≤Real.sqrt N := (Real.le_sqrt (by positivity) nr.le).mpr (by linarith only [nlarge])
  let D := 1024+128*A*(M+1)+2*((N:ℝ)+8*M)*(M+1)+8*M
  have dp : 0<D := by dsimp only [D]; positivity
  obtain ⟨d₀,dlarge⟩ := exists_nat_gt (D^2+16)
  refine ⟨max d d₀,?_⟩
  intro k m cut v vp hs norm budget wM
  let b := min k m
  let W := tailWeight v
  let H := x v k
  let q := H/(k:ℝ)
  let E := q*Real.sqrt b
  have bd : d₀≤b := by dsimp only [b]; omega
  have LB : (d₀:ℝ)≤b := by exact_mod_cast bd
  have large : 16≤b := by exact_mod_cast (show (16:ℝ)≤b by linarith only [LB,dlarge,sq_nonneg D])
  have bk : b≤k := min_le_left _ _
  have bm : b≤m := min_le_right _ _
  have hk : 16≤k := by omega
  have hm : 0<m := by omega
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have br : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have sn := Real.sqrt_pos.mpr br
  have one : 1≤Real.sqrt (b:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1≤b by omega))
  have sq := Real.sq_sqrt br.le
  have dr : D≤Real.sqrt (b:ℝ) := (Real.le_sqrt dp.le br.le).mpr (by linarith only [dlarge,LB])
  have hn : 0≤H := universal_x_nonnegative (by omega) v vp
  have qn : 0≤q := div_nonneg hn kp.le
  have en : 0≤E := mul_nonneg qn sn.le
  have eqH : H=q*k := (div_mul_cancel₀ _ kp.ne').symm
  have wp := (tail_weight_comparison hm v vp hs).1
  change 0<W at wp
  change W≤M at wM
  have coarse : q*(M+1)≤1/128 := by
    apply (mul_le_mul_of_nonneg_right budget (show 0≤M+1 by positivity)).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ sn]
    dsimp only [D] at dr
    nlinarith only [dr,mul_nonneg (show 0≤(N:ℝ)+8*M by positivity) (show 0≤M+1 by positivity),mp]
  have Wk : 8*W<(k:ℝ) := by
    have rootle : Real.sqrt (b:ℝ)≤b := (Real.sqrt_le_iff.mpr ⟨br.le,by nlinarith only [sq,mul_le_mul_of_nonneg_right one sn.le,show (1:ℝ)≤b by exact_mod_cast (show 1≤b by omega),mul_nonneg (sub_nonneg.mpr (show (1:ℝ)≤b by exact_mod_cast (show 1≤b by omega))) br.le]⟩)
    have bk' : (b:ℝ)≤k := by exact_mod_cast bk
    dsimp only [D] at dr
    nlinarith only [wM,dr,rootle,bk',mul_nonneg ap.le (show 0≤M+1 by positivity),mul_nonneg (show 0≤(N:ℝ)+8*M by positivity) (show 0≤M+1 by positivity)]
  let a := v ⟨k,by omega⟩
  have az : 0<a := vp _
  have top := first_tail_budget (by omega) hm v vp hs norm
  change (k+1:ℝ)*a≤H*(W*(1+a)+1) at top
  have ac : a≤2*q*(M+1) := by
    have upper := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right wM (show 0≤1+a by positivity)) (le_refl 1)) hn
    have leg : a≤q*(M*(1+a)+1) := by
      apply le_of_mul_le_mul_left (a:=(k:ℝ)) _ kp
      rw [eqH] at top upper
      linarith only [top,upper,az]
    have qa : q*M≤1/2 := by linarith only [coarse,qn]
    nlinarith only [leg,mul_le_mul_of_nonneg_right qa az.le]
  have aa : a≤1 := by nlinarith only [ac,coarse]
  have qW : 64*1*q*W≤1 := by
    nlinarith only [coarse,qn,mul_le_mul_of_nonneg_left wM qn]
  have head := normalized_exclusion_budget (by omega) hm v vp norm
  obtain ⟨l,ll,_,ranges⟩ := gaussian_prefix_summation hk v vp hs wp (le_refl (1:ℝ)) head Wk qW
  obtain ⟨r,rm,fit,coverW⟩ := cover k m (by omega) v vp hs norm budget wM
  have rb : r≤b := by dsimp only [b]; omega
  let z (i : Fin m) := v (i.natAdd k)
  let F := extendedTail (fun i : Fin m => z i/(1+z i))
  let P := ∑i : Fin r,z (i.castLE rm)/(1+z (i.castLE rm))
  have eq (j : ℕ) (jr : j<r) : F j=z ⟨j,by omega⟩/(1+z ⟨j,by omega⟩) := dif_pos (by omega)
  have atmost (j : ℕ) (jr : j<r) : F j≤v ⟨k+j,by omega⟩ := by
    rw [eq j jr]
    let i : Fin m := ⟨j,by omega⟩
    have pr : 0<z i := vp _
    exact div_le_self pr.le (by linarith only [pr])
  have cap (j : ℕ) (jr : j<r) : F j≤a := (atmost j jr).trans (hs (by change k≤k+j; omega))
  have nbudget : (8:ℝ)*1≤N := by
    have g : (1024:ℝ)≤N := by exact_mod_cast ncrit
    linarith only [g]
  have sum := ranges N r ncrit nbudget rm fit F a a az.le az.le cap (fun _ => cap) atmost
  have idsum : (∑j∈range r,F j)=P := by
    rw [←Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl (fun i _ => eq i.val i.isLt)
  rw [idsum] at sum
  have ll' : (l:ℝ)≤2*M := ll.trans (mul_le_mul_of_nonneg_left wM (by norm_num))
  have zlow : ((l:ℝ)+1)/Real.sqrt N+4≤5 := by
    have sl : ((l:ℝ)+1)/Real.sqrt N≤1 := (div_le_one nroot).mpr (by linarith only [ll',select])
    linarith only [sl]
  have rgt : q*Real.sqrt r≤E := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast rb)) qn
  have main := mul_le_mul_of_nonneg_left zlow (show 0≤44000*q*Real.sqrt r by positivity)
  have dot : 2*((N:ℝ)+8*M)*(M+1)≤Real.sqrt b := by
    dsimp only [D] at dr
    nlinarith only [dr,mul_nonneg ap.le (show 0≤M+1 by positivity),mp]
  have first : ((N:ℝ)+4*l)*a≤E := by
    have nn : 0≤(N:ℝ)+4*l := by positivity
    have lower := mul_le_mul ac (show (N:ℝ)+4*l≤(N:ℝ)+8*M by linarith) nn (show 0≤2*q*(M+1) by positivity)
    have mo := mul_le_mul_of_nonneg_left dot qn
    dsimp only [E]
    nlinarith only [lower,mo]
  change P≤(N:ℝ)*a+4*(l:ℝ)*a+2*(22000*q*(((l:ℝ)+1)/Real.sqrt N+4))*Real.sqrt r at sum
  have pc : P≤220001*E := by nlinarith only [sum,main,first,rgt]
  change W≤3*P+41943040*q*Real.sqrt b at coverW
  have full := (tail_weight_comparison hm v vp hs).2.2
  change _≤(1+a)*W at full
  change _≤100000000*E
  nlinarith only [full,mul_le_mul_of_nonneg_right aa wp.le,coverW,pc,en]

#print axioms bounded_weight_refinement
end VolumePaper.MultiEnd

