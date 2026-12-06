import VolumePaper.PairEndDirectBasicMerits
import VolumePaper.DiffuseMean

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.Diffuse
open scoped BigOperators Classical
noncomputable section

/-- Elementary-symmetric upper mean after replacing the remainder beyond four
specified atoms by diffuse dust of its actual mass. All four atoms are kept
jointly in numerator and denominator. No limiting spectral model is assumed. -/
theorem direct_dust_upper {n : ℕ} (hn : 4≤n) (v : Fin n → ℝ) (vp : ∀i,0<v i)
    (p : Fin 4 ↪ Fin n) :
    let s := (((univ.erase (p 0)).erase (p 1)).erase (p 2)).erase (p 3)
    let R := ∑j∈s,v j
    let a := v (p 0)
    let b := v (p 1)
    let A := v (p 2)
    let B := v (p 3)
    let c := a+b+A+B
    let d := a*b+(a+b)*(A+B)+A*B
    let e := a*b*(A+B)+(a+b)*A*B
    y v 2≤3*(e+d*R+c*R^2/2+R^3/6)/(d+c*R+R^2/2) := by
  let s₁ := univ.erase (p 0)
  let s₂ := s₁.erase (p 1)
  let s₃ := s₂.erase (p 2)
  let s := s₃.erase (p 3)
  let R := ∑j∈s,v j
  let u := espOn v s 2
  let t := espOn v s 3
  let a := v (p 0)
  let b := v (p 1)
  let A := v (p 2)
  let B := v (p 3)
  let c := a+b+A+B
  let d := a*b+(a+b)*(A+B)+A*B
  let e := a*b*(A+B)+(a+b)*A*B
  have append (S : Finset (Fin n)) (i : Fin n) (hi : i∈S) (k : ℕ) :
      espOn v S (k+1)=espOn v (S.erase i) (k+1)+v i*espOn v (S.erase i) k := by
    simpa only [insert_erase hi] using esp_insert v (notMem_erase i S) k
  have h0 := append univ (p 0) (mem_univ _)
  have h1 := append s₁ (p 1) (by simp [s₁,p.injective.eq_iff])
  have h2 := append s₂ (p 2) (by simp [s₁,s₂,p.injective.eq_iff,show (2:Fin 4)≠1 by decide])
  have h3 := append s₃ (p 3) (by simp [s₁,s₂,s₃,p.injective.eq_iff,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide])
  change ∀k,espOn v univ (k+1)=espOn v s₁ (k+1)+a*espOn v s₁ k at h0
  change ∀k,espOn v s₁ (k+1)=espOn v s₂ (k+1)+b*espOn v s₂ k at h1
  change ∀k,espOn v s₂ (k+1)=espOn v s₃ (k+1)+A*espOn v s₃ k at h2
  change ∀k,espOn v s₃ (k+1)=espOn v s (k+1)+B*espOn v s k at h3
  have degree0 (q : Finset (Fin n)) : espOn v q 0=1 := by simp [espOn]
  have degree1 : espOn v s 1=R := by simp [espOn,R,powersetCard_one]
  have E2 : elementary v 2=d+c*R+u := by
    change espOn v univ 2=_
    rw [h0 1,h1 1,h1 0,h2 1,h2 0,h3 1,h3 0,degree1]
    simp only [degree0]
    dsimp only [d,c,u]; ring
  have E3 : elementary v 3=e+d*R+c*u+t := by
    change espOn v univ 3=_
    rw [h0 2,h1 2,h1 1,h2 2,h2 1,h2 0,h3 2,h3 1,h3 0,degree1]
    simp only [degree0]
    dsimp only [e,d,c,u,t]; ring
  have all : (∑i,v i)=c+R := by
    have h := h0 0
    rw [h1 0,h2 0,h3 0,degree1] at h
    simp only [degree0,mul_one] at h
    change elementary v 1=_ at h
    rw [universal_elementary_one] at h
    dsimp only [c]; linarith
  have uv := esp_count v (fun i => (vp i).le) s 1
  have tv := esp_count v (fun i => (vp i).le) s 2
  rw [degree1] at uv
  norm_num at uv tv
  change 2*u≤R*R at uv
  change 3*t≤R*u at tv
  have count := esp_count v (fun i => (vp i).le) univ 2
  norm_num at count
  change 3*elementary v 3≤(∑i,v i)*elementary v 2 at count
  rw [all] at count
  let q := elementary v 3/elementary v 2
  have den := universal_elementary_positive (by omega : 2≤n) v vp
  have exactq : q*elementary v 2=elementary v 3 := div_mul_cancel₀ _ den.ne'
  have ap : 0<a := vp _
  have bp : 0<b := vp _
  have Ap : 0<A := vp _
  have Bp : 0<B := vp _
  have cp : 0<c := by dsimp [c]; positivity
  have rp : 0≤R := sum_nonneg (fun i _ => (vp i).le)
  have qbound : q≤c+R/3 := (div_le_iff₀ den).mpr (by nlinarith only [count,mul_pos cp den])
  have ucap : 0≤R^2/2-u := by nlinarith only [uv]
  have dq : q*(R^2/2-u)≤(c+R/3)*(R^2/2-u) := mul_le_mul_of_nonneg_right qbound ucap
  rw [E2,E3] at exactq
  have dp : 0<d := by dsimp [d]; positivity
  change y v 2≤3*(e+d*R+c*R^2/2+R^3/6)/(d+c*R+R^2/2)
  rw [show y v 2=3*q by change (2+1:ℝ)*elementary v 3/elementary v 2=3*(elementary v 3/elementary v 2); ring,
      le_div_iff₀ (by positivity)]
  nlinarith only [dq,exactq,tv]

end
end VolumePaper.PairEnd

