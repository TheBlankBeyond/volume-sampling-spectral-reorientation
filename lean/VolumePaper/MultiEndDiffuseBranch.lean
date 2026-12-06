import VolumePaper.MultiEndConverseFinite
import VolumePaper.MultiEndReserveBudget
import VolumePaper.MultiEndDiffusePiles
import VolumePaper.UniversalInfimum

namespace VolumePaper.MultiEnd
open Finset VolumePaper.Model
open scoped BigOperators

/-- Diffuse branch of the multilevel converse on the original positive
spectrum. Unit reciprocal-budget hypotheses select the reserve automatically;
the active frame estimate uses newly constructed, exhaustive disjoint piles. -/
theorem diffuse_converse_branch {k g t p m : ℕ} (hg : 0<g) (ht : 0<t) (hm : 0<m)
    (rk : 2*(t*g)≤k) (v : Fin (k+(p+(t*g+m))) → ℝ) (hv : ∀i,0<v i) (hs : Antitone v)
    {M H : ℝ} (hM : 0<M) (big : 8*M<(k:ℝ)) (groupSize : 2*M<(g:ℝ))
    (head : (∑i : Fin k,1/(1+v (i.castAdd (p+(t*g+m))))) ≤ M)
    (budget : x v k≤H) (strong : H<(k:ℝ)/(8*M))
    (mass : 3/(4:ℝ)≤∑j : Fin (t*g+m),v ((j.natAdd p).natAdd k))
    (atom : ∀j : Fin (t*g+m),v ((j.natAdd p).natAdd k)≤1/(16*(k:ℝ))) :
    B (t+t) t ≤ 4*((t+t)*g:ℕ)*H := by
  classical
  let r := t*g
  let N := (t+t)*g
  let w (i : Fin k) := v (i.castAdd (p+(t*g+m)))
  let l := (univ.filter (fun i => w i<1)).card
  have wr : Antitone w := fun i j le => hs le
  have rp : 0<r := Nat.mul_pos ht hg
  have kp : 0<(k:ℝ) := by linarith only [hM,big]
  have np : 0<N := Nat.mul_pos (by omega) hg
  have nr : N=r+r := by dsimp [N,r]; rw [Nat.add_mul]
  have np' : 0<(N:ℝ) := by exact_mod_cast np
  obtain ⟨ll,rl,signal,pp,cost,reserve⟩ := protected_head_thresholds rp rk w (fun _=>hv _) wr hM head big
  have gl : l<g := by exact_mod_cast (lt_of_le_of_lt ll groupSize)
  let L := v ⟨r-1,by dsimp [r] at *; omega⟩
  change (k:ℝ)/(4*M)≤L at signal
  let V := ∑i : Fin (k-r-l),(v ⟨r+i.val,by have := i.isLt; omega⟩)⁻¹
  change (k:ℝ)/(8*M)≤(k-r-l:ℕ)/V at reserve
  let τ (j : Fin (p+(t*g+m))) := v (j.natAdd k)
  have ordered : Antitone τ := by
    intro i j le
    exact hs (show i.natAdd k ≤ j.natAdd k by change k+i.val≤k+j.val; omega)
  obtain ⟨comp,nc,piles,ap,fr,masses⟩ :=
    diffuse_tail_placement (c:=r) np hm τ (fun _=> (hv _).le) ordered (1/(16*(k:ℝ))) atom
  let η := 1/(2*(N:ℝ))
  have hpη : 0<η := by dsimp [η]; positivity
  have actual i : η≤∑j∈piles i, τ j := by
    apply le_trans _ (masses i)
    apply (le_div_iff₀ np').mpr
    have rc : (r:ℝ)+(N:ℝ)≤4*k := by
      have rr : 2*(r:ℝ)≤k := by exact_mod_cast rk
      have nn : (N:ℝ)=r+r := by exact_mod_cast nr
      linarith
    have lost : ((r:ℝ)+N)*(1/(16*(k:ℝ)))≤1/4 := by
      rw [←mul_div_assoc]
      apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
      linarith
    change 1/(2*(N:ℝ))*(N:ℝ)≤(∑j : Fin (t*g+m),v ((j.natAdd p).natAdd k))-_
    have half : 1/(2*(N:ℝ))*(N:ℝ)=1/2 := by field_simp
    rw [half]
    linarith only [lost,mass]
  have lp : 0<L := hv _
  have tw : (k:ℝ)/(4*M)=2*((k:ℝ)/(8*M)) := by ring
  have half : H/L<1/2 := by
    apply (div_lt_div_iff₀ lp (by norm_num : (0:ℝ)<2)).mpr
    linarith only [strong,signal,tw]
  have before : H<L := by linarith only [strong,signal,tw,lp]
  have Bnd := direct_converse_frame gl ht (Nat.le_add_right t t) rl v hv hs comp
    (by rw [nc,show (t+t)*g=N from rfl,nr]; omega) piles ap fr hpη actual budget before
    (Or.inr (strong.trans_le reserve))
  change B (t+t) t≤H/(η*((g-l:ℕ)-H/L)) at Bnd
  have gn : (1:ℝ)≤(g-l:ℕ) := by exact_mod_cast (show 1≤g-l by omega)
  have hH : 0≤H := (universal_x_nonnegative (by omega) v hv).trans budget
  have gap : 0<η*((g-l:ℕ)-H/L) := mul_pos hpη (by linarith)
  apply Bnd.trans
  apply (div_le_iff₀ gap).mpr
  have equal : 4*(N:ℝ)*H*η=2*H := by dsimp [η]; field_simp; ring
  change H≤4*(N:ℝ)*H*(η*((g-l:ℕ)-H/L))
  rw [←mul_assoc,equal]
  nlinarith only [mul_le_mul_of_nonneg_left gn hH,mul_le_mul_of_nonneg_left half.le hH]

#print axioms diffuse_converse_branch
end VolumePaper.MultiEnd
