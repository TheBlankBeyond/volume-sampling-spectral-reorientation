import VolumePaper.MultiEndAspectCover
import VolumePaper.MultiEndPrefixSummation

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

/-- Uniform normalized localization, simultaneously quantitative in the
first tail inclusion and the scaled physical game budget. The constants
depend only on the bound for the latter. -/
theorem uniform_tail_weight {A : ℝ} (ap : 0<A) :
    ∃C : ℝ,0<C ∧ ∃d : ℕ,∀ k m : ℕ,∀ (_hm : 0<m),d≤min k m →
    ∀v : Fin (k+m)→ℝ,(∀j,0<v j) → Antitone v → elementary v (k+1)=elementary v k →
    x v k/(k:ℝ)≤A/Real.sqrt (min k m:ℕ) →
    tailWeight v≤C*(min 1 (v ⟨k,by omega⟩)+(x v k/k)*Real.sqrt (min k m:ℕ)) := by
  obtain ⟨Q,qp,d,cover⟩ := physical_prefix_covers_weight ap
  let K := 64*1024*(2*A+10*A^2)
  have kn : 0≤K := by dsimp only [K]; positivity
  obtain ⟨N,nlarge⟩ := exists_nat_gt (1024+8*K+(2000000*A)^2)
  have n1 : 1024≤N := by exact_mod_cast (show (1024:ℝ)≤N by linarith only [nlarge,kn,sq_nonneg (2000000*A)])
  have nk : 8*K≤N := by linarith only [nlarge,sq_nonneg (2000000*A)]
  have nr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have root := Real.sqrt_pos.mpr nr
  have strength : 2000000*A≤Real.sqrt (N:ℝ) :=
    (Real.le_sqrt (by positivity) nr.le).mpr (by linarith only [nlarge,kn])
  let V := 132000*(K/Real.sqrt N+4)+Q
  have vn : 0<V := by dsimp only [V]; positivity
  let C := 6*(N:ℝ)+2*V
  have cp : 0<C := by dsimp only [C]; positivity
  obtain ⟨d₀,dlarge⟩ := exists_nat_gt ((16*(2+10*A))^2+16)
  refine ⟨C,cp,max d d₀,?_⟩
  intro k m hm cut v vp hs norm budget
  let b := min k m
  let W := tailWeight v
  let q := x v k/(k:ℝ)
  let E := q*Real.sqrt b
  have bd : d₀≤b := by dsimp [b]; omega
  have br : (d₀:ℝ)≤b := by exact_mod_cast bd
  have bigb : 16≤b := by exact_mod_cast (show (16:ℝ)≤b by linarith only [br,dlarge,sq_nonneg (16*(2+10*A))])
  have bk : b≤k := min_le_left _ _
  have hk : 16≤k := by omega
  have bp : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have sq := Real.sq_sqrt bp.le
  have sp := Real.sqrt_pos.mpr bp
  have s1 : 1≤Real.sqrt (b:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1≤b by omega))
  have qn : 0≤q := div_nonneg (universal_x_nonnegative (Nat.le_add_right k m) v vp) kp.le
  have en : 0≤E := mul_nonneg qn sp.le
  have ea : E≤A := (le_div_iff₀ sp).mp budget
  have coarse := coarse_weight_screen (by omega) hm v vp hs norm ap budget
  change W≤2+10*A*Real.sqrt b ∧ q*W≤2*A+10*A^2 at coarse
  have wp := (tail_weight_comparison hm v vp hs).1
  change 0<W at wp
  have large : 8*W<(k:ℝ) := by
    have s : 16*(2+10*A)<Real.sqrt (b:ℝ) := (Real.lt_sqrt (by positivity)).mpr (by linarith only [br,dlarge])
    have rr := mul_lt_mul_of_pos_right s sp
    rw [←pow_two,sq] at rr
    have bb : (b:ℝ)≤k := by exact_mod_cast bk
    nlinarith only [rr,coarse.1,bb,s1,mul_nonneg ap.le sp.le]
  have Kb : 64*1024*q*W≤K := by
    dsimp only [K]
    linarith only [coarse.2]
  have heads := normalized_exclusion_budget (by omega) hm v vp norm
  obtain ⟨l,ll,weak,sums⟩ := gaussian_prefix_summation hk v vp hs wp (by norm_num : (1:ℝ)≤1024) heads large Kb
  obtain ⟨r,rm,fit,allW⟩ := cover k m (by omega) v vp hs norm budget
  have rb : r≤b := by dsimp [b]; omega
  let z (i : Fin m) := v (i.natAdd k)
  let F := extendedTail (fun i : Fin m => z i/(1+z i))
  let a := min 1 (v ⟨k,by omega⟩)
  have an : 0≤a := le_min zero_le_one (vp _).le
  have near (j : ℕ) (jr : j<r) : F j=z ⟨j,by omega⟩/(1+z ⟨j,by omega⟩) := dif_pos (by omega)
  have val (i : Fin m) : 0<z i := vp _
  have leval (i : Fin m) : z i/(1+z i)≤z i := div_le_self (val i).le (by linarith only [val i])
  have cap (j : ℕ) (jr : j<r) : F j≤a := by
    rw [near j jr]
    let i : Fin m := ⟨j,by omega⟩
    exact le_min ((div_le_one (by linarith only [val i])).mpr (by linarith))
      ((leval i).trans (hs (show (⟨k,by omega⟩ : Fin (k+m)) ≤ i.natAdd k by change k≤k+i.val; omega)))
  have small (pos : 0<l) (j : ℕ) (jr : j<r) : F j≤(1/1024:ℝ) := by
    let i : Fin m := ⟨j,by omega⟩
    have ll := weak pos i
    rw [near j jr]
    apply (leval i).trans
    dsimp only [z]
    linarith only [ll]
  let P := ∑i : Fin r,z (i.castLE rm)/(1+z (i.castLE rm))
  have idsum : (∑j∈range r,F j)=P := by
    rw [←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    exact near i.val i.isLt
  have sum := sums N r n1 nk rm fit F a (1/1024) an (by norm_num) cap small
    (fun j jr => (near j jr).le.trans (leval ⟨j,by omega⟩))
  rw [idsum] at sum
  have rr : q*Real.sqrt r≤E := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast rb)) qn
  let Z := ((l:ℝ)+K)/Real.sqrt N+4
  have zn : 0≤Z := by dsimp only [Z]; positivity
  have mult := mul_le_mul_of_nonneg_right rr (show 0≤132000*Z by positivity)
  change W≤3*P+(Q*q)*Real.sqrt b at allW
  rw [mul_assoc] at allW
  change P≤N*a+4*(l:ℝ)*(1/1024)+2*(22000*q*Z)*Real.sqrt r at sum
  have combine : W≤3*N*a+(12/1024)*(l:ℝ)+132000*E*Z+Q*E := by
    nlinarith only [allW,sum,mult]
  have payl : (12/1024:ℝ)*l≤W/8 := by linarith only [ll,wp]
  have strength' : 132000*2*A/Real.sqrt N≤1/4 := (div_le_iff₀ root).mpr (by linarith only [strength,ap])
  have R : 132000*E*((l:ℝ)/Real.sqrt N)≤W/4 := by
    have le := mul_le_mul ea ll (Nat.cast_nonneg l) ap.le
    have area := mul_le_mul_of_nonneg_right le (show 0≤132000/Real.sqrt N by positivity)
    have endp := mul_le_mul_of_nonneg_right strength' wp.le
    calc 132000*E*((l:ℝ)/Real.sqrt N)=E*l*(132000/Real.sqrt N) := by ring
         _ ≤ _ := area
         _ = (132000*2*A/Real.sqrt N)*W := by ring
         _ ≤ _ := endp.trans_eq (by ring)
  have bound : W≤3*N*a+W/8+W/4+V*E := by
    dsimp only [V,Z] at *
    rw [add_div] at combine
    nlinarith only [combine,payl,R]
  change W≤C*(a+E)
  dsimp only [C]
  nlinarith only [bound,mul_nonneg vn.le an,mul_nonneg nr.le en,wp]

#print axioms uniform_tail_weight
end VolumePaper.MultiEnd

