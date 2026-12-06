import VolumePaper.PairEndFiniteRemainder

namespace VolumePaper.PairEnd
open Finset VolumePaper.Model VolumePaper.Diffuse
open scoped BigOperators Classical
noncomputable section

/-- Cardinality-sensitive upper mean with the first four atoms fixed and
    every remaining atom replaced by their common average. -/
theorem finite_four_atom_upper_mean {n : ℕ} (hn : 4≤n) (v : Fin n→ℝ) (vp : ∀i,0<v i)
    (p : Fin 4 ↪ Fin n) (N : ℝ) (N1 : 1≤N) :
    let s := (((univ.erase (p 0)).erase (p 1)).erase (p 2)).erase (p 3)
    let R := ∑j∈s,v j
    let a := v (p 0)
    let b := v (p 1)
    let A := v (p 2)
    let B := v (p 3)
    let c := a+b+A+B
    let d := a*b+(a+b)*(A+B)+A*B
    let e := a*b*(A+B)+(a+b)*A*B
    let U := (N-1)*R^2/(2*N)
    let V := (N-2)*R/(3*N)*U
    (s.card:ℝ)≤N → (∀i∈s,v i≤c) → y v 2≤3*(e+d*R+c*U+V)/(d+c*R+U) := by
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
  let q := elementary v 3/elementary v 2
  dsimp only
  intro size cap
  have ap : 0<a := vp _
  have bp : 0<b := vp _
  have Ap : 0<A := vp _
  have Bp : 0<B := vp _
  have Rn : 0≤R := sum_nonneg (fun i _ => (vp i).le)
  have cn : 0≤c := by dsimp only [c]; positivity
  have dp : 0<d := by dsimp only [d]; positivity
  have ord : R≤N*c := by
    change ∀i∈s,v i≤c at cap
    change (s.card:ℝ)≤N at size
    calc
      R≤∑_∈s,c := sum_le_sum cap
      _=(s.card:ℝ)*c := by rw [sum_const,nsmul_eq_mul]
      _≤N*c := mul_le_mul_of_nonneg_right size cn
  have up : 0≤u := sum_nonneg (fun _ _ => prod_nonneg (fun i _ => (vp i).le))
  have e2p := universal_elementary_positive (by omega : 2≤n) v vp
  have capq := esp_count v (fun i => (vp i).le) univ 2
  norm_num at capq
  change 3*elementary v 3≤(∑i,v i)*elementary v 2 at capq
  rw [all] at capq
  have qcap : 3*q≤c+R := by
    change 3*(elementary v 3/elementary v 2)≤_
    rw [←mul_div_assoc,div_le_iff₀ e2p]
    exact capq
  have exactq : q*(d+c*R+u)=e+d*R+c*u+t := by
    rw [←E2,←E3]
    exact div_mul_cancel₀ _ e2p.ne'
  have bounds := finite_counts_padded v (fun i => (vp i).le) s N size
  have H := flat_remainder_fraction N R c d e u t q N1 Rn cn dp ord up
    bounds.1 bounds.2 qcap exactq
  rw [show y v 2=3*q by change (2+1:ℝ)*elementary v 3/elementary v 2=3*(elementary v 3/elementary v 2); ring,
    mul_div_assoc]
  exact mul_le_mul_of_nonneg_left H (by norm_num)

end
end VolumePaper.PairEnd

