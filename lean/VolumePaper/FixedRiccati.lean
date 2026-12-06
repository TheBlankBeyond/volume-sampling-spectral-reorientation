import VolumePaper.MatchedRayAssembly
import VolumePaper.CampaignIII
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace VolumePaper.MatchedRay
open Polynomial Set

noncomputable def logDerivative (P : ℝ[X]) (t : ℝ) : ℝ :=
  P.derivative.eval t/P.eval t

private theorem logDerivative_formula (P : ℝ[X]) {t : ℝ} (ht : P.eval t≠0) :
    deriv (logDerivative P) t + (logDerivative P t)^2 =
      P.derivative.derivative.eval t/P.eval t := by
  have h := (P.derivative.hasDerivAt t).div (P.hasDerivAt t) ht
  change HasDerivAt (logDerivative P) _ t at h
  rw [h.deriv]
  unfold logDerivative
  field_simp [ht]
  <;> ring

theorem normalized_riccati (P Z : ℝ[X]) {a b M t : ℝ}
    (ht : 0<t) (hP : 0<P.eval t) (hZ : 0<Z.eval t) (hM : 0<M)
    (hp : b*P.eval t≤differential P a t) (hz : differential Z a t=M*Z.eval t) :
    let w := b/M
    let v := fun s => logDerivative P s - w*logDerivative Z s
    w*(1-w)*(logDerivative Z t)^2 ≤ deriv v t +
      (logDerivative P t+w*logDerivative Z t+(1+(a+1)*t)/(t*(1+t)))*v t := by
  let w := b/M
  let c := t*(1+t)
  let B := 1+(a+1)*t
  let R := logDerivative P t
  let Y := logDerivative Z t
  have hc : 0<c := mul_pos ht (by linarith)
  have hRp := logDerivative_formula P hP.ne'
  have hYp := logDerivative_formula Z hZ.ne'
  have hmul : w*M=b := div_mul_cancel₀ _ hM.ne'
  have hineq : w*M≤c*(deriv (logDerivative P) t+R^2)+B*R := by
    rw [hmul]
    change _ ≤ c*(deriv (logDerivative P) t+(logDerivative P t)^2) + B*logDerivative P t
    rw [hRp,logDerivative,←mul_div_assoc,←mul_div_assoc,←add_div]
    apply (le_div_iff₀ hP).2
    exact hp
  have hmean : M=c*(deriv (logDerivative Z) t+Y^2)+B*Y := by
    change _ = c*(deriv (logDerivative Z) t+(logDerivative Z t)^2)+B*logDerivative Z t
    rw [hYp,logDerivative,←mul_div_assoc,←mul_div_assoc,←add_div]
    exact ((div_eq_iff hZ.ne').2 hz).symm
  have hdP : HasDerivAt (logDerivative P) (deriv (logDerivative P) t) t := by
    exact ((P.derivative.hasDerivAt t).div (P.hasDerivAt t) hP.ne').differentiableAt.hasDerivAt
  have hdZ : HasDerivAt (logDerivative Z) (deriv (logDerivative Z) t) t := by
    exact ((Z.derivative.hasDerivAt t).div (Z.hasDerivAt t) hZ.ne').differentiableAt.hasDerivAt
  have Hv := hdP.sub (hdZ.const_mul w)
  change HasDerivAt (fun s => logDerivative P s - w*logDerivative Z s) _ t at Hv
  change w*(1-w)*Y^2 ≤ deriv (fun s => logDerivative P s - w*logDerivative Z s) t+
    (R+w*Y+B/c)*(R-w*Y)
  rw [Hv.deriv]
  exact VolumeCampaignIII.riccati_forcing c B w M R Y _ _ hc hineq hmean

/-- A fixed positive forcing over an interval gives a uniform lower gap.
The comparison is with a rational barrier, avoiding integration imports. -/
theorem forced_gap {v : ℝ → ℝ} {L U A F : ℝ} (hLU : L≤U) (hA : 0≤A)
    (hF : 0≤F) (hv₀ : 0≤v L) (hcont : ContinuousOn v (Icc L U))
    (hder : ∀ s ∈ Ioo L U, DifferentiableAt ℝ v s)
    (hforce : ∀ s ∈ Ioo L U, F≤deriv v s+A*v s) :
    F*(U-L)/(1+A*(U-L)) ≤ v U := by
  let g (s : ℝ) := F*(s-L)/(1+A*(s-L))
  let f (s : ℝ) := Real.exp (A*(s-L))*(v s-g s)
  have hd (s : ℝ) (hs : L≤s) : 0<1+A*(s-L) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hA (sub_nonneg.mpr hs))
  have hg (s : ℝ) (hs : L≤s) :
      HasDerivAt g (F/(1+A*(s-L))^2) s := by
    have hn := ((hasDerivAt_id s).sub_const L).const_mul F
    have hden := (((hasDerivAt_id s).sub_const L).const_mul A).const_add 1
    convert hn.div hden (hd s hs).ne' using 1
    simp only [id_eq,one_mul]
    ring
  have he (s : ℝ) :
      HasDerivAt (fun x => Real.exp (A*(x-L))) (A*Real.exp (A*(s-L))) s := by
    convert (((hasDerivAt_id s).sub_const L).const_mul A).exp using 1
    simp only [one_mul,id_eq,mul_one]
    ring
  have hcg : ContinuousOn g (Icc L U) := fun s hs =>
    (hg s hs.1).continuousAt.continuousWithinAt
  have hce : ContinuousOn (fun x => Real.exp (A*(x-L))) (Icc L U) :=
    fun s _ => (he s).continuousAt.continuousWithinAt
  have hf : ContinuousOn f (Icc L U) := hce.mul (hcont.sub hcg)
  have hm : MonotoneOn f (Icc L U) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc L U) hf
    · intro s hs
      have hs' : s∈Ioo L U := by simpa only [interior_Icc] using hs
      exact ((he s).mul ((hder s hs').hasDerivAt.sub (hg s hs'.1.le))).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s∈Ioo L U := by simpa only [interior_Icc] using hs
      have H := ((he s).mul ((hder s hs').hasDerivAt.sub (hg s hs'.1.le))).deriv
      change deriv f s = _ at H
      rw [H]
      have hsg : F/(1+A*(s-L))^2 + A*g s≤F := by
        have hgg : A*g s=F*(A*(s-L))/(1+A*(s-L)) := by
          dsimp [g]
          rw [← mul_div_assoc]
          congr 1
          ring
        rw [hgg,show F/(1+A*(s-L))^2 + F*(A*(s-L))/(1+A*(s-L)) =
          F - F*(A*(s-L))/(1+A*(s-L))^2 by field_simp [(hd s hs'.1.le).ne']; ring]
        exact sub_le_self _ (div_nonneg (mul_nonneg hF (mul_nonneg hA
          (sub_nonneg.mpr hs'.1.le))) (sq_nonneg _))
      have hh := hforce s hs'
      have hlast : 0 ≤ deriv v s + A*v s - (F/(1+A*(s-L))^2 + A*g s) := by linarith
      have heq : A*Real.exp (A*(s-L))*(v s-g s)+Real.exp (A*(s-L))*
          (deriv v s-F/(1+A*(s-L))^2) =
          Real.exp (A*(s-L))*(deriv v s + A*v s - (F/(1+A*(s-L))^2 + A*g s)) := by ring
      simp only [Pi.sub_apply]
      rw [heq]
      exact mul_nonneg (Real.exp_pos _).le hlast
  have H := hm (show L∈Icc L U from ⟨le_rfl,hLU⟩)
    (show U∈Icc L U from ⟨hLU,le_rfl⟩) hLU
  have h0 : f L = v L := by simp [f,g]
  rw [h0] at H
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hv₀.trans H) (Real.exp_pos _))

end VolumePaper.MatchedRay
