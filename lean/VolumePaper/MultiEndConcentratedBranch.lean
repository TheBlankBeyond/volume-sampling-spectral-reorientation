import VolumePaper.MultiEndConverseFinite
import VolumePaper.MultiEndReserveBudget
import VolumePaper.UniversalInfimum

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

theorem grouped_population_scales {N K : ℕ} (hn : 0<N) (hkn : N≤K) :
    K≤2*(N*(K/N)) ∧ N*((K+N-1)/N)≤2*K := by
  have div := Nat.div_pos hkn hn
  have count := Nat.mod_add_div K N
  have rem := Nat.mod_lt K hn
  have scaled := Nat.mul_le_mul_left N (show 1≤K/N from div)
  simp only [Nat.mul_one] at scaled
  have upper := Nat.div_mul_le_self (K+N-1) N
  rw [Nat.mul_comm ((K+N-1)/N) N] at upper
  omega

/-- Concentrated branch at an arbitrary fixed active prefix. It uses the
physical inverse comparison, with all balanced populations and the actual
harmonic reserve. The remaining atom assumption is exactly the tail-rank
screen supplied by the prefix estimate. -/
theorem concentrated_converse_branch {k m r g t b : ℕ} (hg : 0<g) (ht : 0<t)
    (hr : 0<r) (rhigh : 2*r≤k) (rlow : k≤3*r) (sr : t*g≤r) (sm : t*g≤m)
    (v : Fin (k+m) → ℝ) (hv : ∀i,0<v i) (hs : Antitone v)
    {M H : ℝ} (hM : 0<M) (big : 8*M<(k:ℝ)) (groupSize : 2*M<(g:ℝ))
    (head : (∑i : Fin k,1/(1+v (i.castAdd m)))≤M) (budget : x v k≤H)
    (strong : H<(k:ℝ)/(96*M))
    (tail : (v ⟨k+t*g-1,by have := Nat.mul_pos ht hg; omega⟩)⁻¹≤32*b) :
    B (t+t) t ≤ 384*((t+t)*g:ℕ)*b*H/(k:ℝ) := by
  classical
  let s := t*g
  let N := (t+t)*g
  let K := s+r
  let w (i : Fin k) := v (i.castAdd m)
  let l := (univ.filter (fun i => w i<1)).card
  let L := v ⟨r-1,by omega⟩
  let a : ℝ := (N:ℝ)*(K/N:ℕ)
  let D : ℝ := (N:ℝ)*((K+N-1)/N:ℕ)/L
  let z := (v ⟨k+s-1,by dsimp [s]; have := Nat.mul_pos ht hg; omega⟩)⁻¹
  let V := ∑i : Fin (k-r-l),(v ⟨r+i.val,by have := i.isLt; omega⟩)⁻¹
  have hH : 0≤H := (universal_x_nonnegative (by omega) v hv).trans budget
  have kp : 0<(k:ℝ) := by linarith only [big,hM]
  have np : 0<N := Nat.mul_pos (by omega) hg
  have nn : N=s+s := by dsimp [N,s]; rw [Nat.add_mul]
  have hNK : N≤K := by change N≤s+r; rw [nn]; exact Nat.add_le_add_left sr s
  have kmax : K≤k := by dsimp [K,s]; omega
  obtain ⟨lo,up⟩ := grouped_population_scales np hNK
  have small : (k:ℝ)≤6*a := by
    have kr : r≤K := Nat.le_add_left r s
    have enough : k≤6*(N*(K/N)) := by omega
    dsimp only [a]
    exact_mod_cast enough
  have numerator : (N:ℝ)*((K+N-1)/N:ℕ)≤2*k := by
    exact_mod_cast (up.trans (Nat.mul_le_mul_left 2 kmax))
  obtain ⟨ll,rl,signal,pp,cost,reserve⟩ := protected_head_thresholds hr rhigh w
    (fun _=>hv _) (fun _ _ le => hs le) hM head big
  have gl : l<g := by exact_mod_cast (lt_of_le_of_lt ll groupSize)
  change (k:ℝ)/(4*M)≤L at signal
  change (k:ℝ)/(8*M)≤(k-r-l:ℕ)/V at reserve
  have lp : 0<L := hv _
  have lim : D≤8*M := by
    apply (div_le_iff₀ lp).mpr
    have mid := (div_le_iff₀ (by positivity : 0<4*M)).mp signal
    nlinarith only [numerator,mid]
  have strict := (lt_div_iff₀ (by positivity : 0<96*M)).mp strong
  have dr : H*D<(k:ℝ)/12 := by
    have mul := mul_le_mul_of_nonneg_left lim hH
    nlinarith only [mul,strict]
  have dp : 0<D := by
    have kN := Nat.div_pos (show N≤K+N-1 by omega) np
    have nr : 0<(N:ℝ) := by exact_mod_cast np
    exact div_pos (mul_pos nr (by exact_mod_cast kN)) lp
  have hhead : H<a/D := (lt_div_iff₀ dp).mpr (by linarith)
  have hres : H<(k-r-l:ℕ)/V := by
    apply lt_of_lt_of_le _ reserve
    apply (lt_div_iff₀ (by positivity : 0<8*M)).mpr
    nlinarith only [hH,hM,strict,mul_nonneg hH hM.le]
  have gap : (k:ℝ)/12≤a*(g-l:ℕ)-H*D := by
    have gn : (1:ℝ)≤(g-l:ℕ) := by exact_mod_cast (show 1≤g-l by omega)
    have ap : 0≤a := by linarith
    have gg := mul_le_mul_of_nonneg_left gn ap
    linarith
  have gapP : 0<a*(g-l:ℕ)-H*D := lt_of_lt_of_le (by positivity) gap
  have bound := inverse_converse_frame hr rl gl ht (Nat.le_add_right t t) sm hNK v hv hs
    budget hhead (Or.inr hres) gapP
  change B (t+t) t≤H*(N:ℝ)*z/(a*(g-l:ℕ)-H*D) at bound
  apply bound.trans
  change H*(N:ℝ)*z/(a*(g-l:ℕ)-H*D)≤384*(N:ℝ)*b*H/(k:ℝ)
  apply (div_le_div_iff₀ gapP kp).mpr
  have tz : z≤32*(b:ℝ) := tail
  have hi := mul_le_mul_of_nonneg_left tz (show 0≤H*(N:ℝ)*k by positivity)
  have low := mul_le_mul_of_nonneg_left gap (show 0≤384*(N:ℝ)*b*H by positivity)
  nlinarith only [hi,low]

#print axioms grouped_population_scales
#print axioms concentrated_converse_branch
end VolumePaper.MultiEnd
