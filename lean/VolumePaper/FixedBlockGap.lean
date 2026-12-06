import VolumePaper.FixedRiccati
import VolumePaper.FixedMeanBounds
import VolumePaper.RidgeSquareEstimate

namespace VolumePaper.Design
open VolumePaper.Model VolumePaper.MatchedRay VolumePaper.Ridge Matrix Polynomial Finset Set
open scoped BigOperators

theorem physical_ridge_le_rank {n d : ℕ} (U : RMat n d) (J : Finset (Fin n))
    (hJ : J.card=d) {s : ℝ} (hs : 0<s) :
    ridgeCost U J s≤(d:ℝ)/s := by
  change ProjectorLimit.ridgeCost U J s≤_
  rw [ProjectorLimit.ridgeCost_eq U J hs]
  calc
    _ ≤ ∑ _ : J, s⁻¹ := sum_le_sum fun i _ => inv_anti₀ hs
      (le_add_of_nonneg_right ((ProjectorLimit.gram_posSemidef U J).eigenvalues_nonneg i))
    _ = _ := by simp [hJ,nsmul_eq_mul,div_eq_mul_inv]

/-- Strict comparison at finite ridge, with explicit dependence on the
frame's own zero-ridge value. -/
theorem ridge_block_strict_gap {n k d : ℕ} (hn : k+d=n) (hd : 0<d)
    (U : RMat n d) (hU : Parseval U) (J : Finset (Fin n)) (hJ : J.card=d)
    {t : ℝ} (ht : 0<t) :
    let M := (d:ℝ)*(k+1)
    let w := basisCost U/M
    let Y := logDerivative (meanPolynomial k d) t
    let gap := w*(1-w)*(M*t)/((1+t*M)^2*(4*(d:ℝ)+4+((n:ℝ)+2)*t))
    (w+gap)*Y ≤ ridgeCost U J t := by
  let M := (d:ℝ)*(k+1)
  let b := basisCost U
  let w := b/M
  let Z := meanPolynomial k d
  let P := frameP U J
  let Y := logDerivative Z
  let R := logDerivative P
  let v (s : ℝ) := R s - w*Y s
  let F := w*(1-w)*(M/(1+t*M))^2
  let A := (4*(d:ℝ)+2)/t + ((n:ℝ)+2)
  let L := t/2
  have hD : 0<(d:ℝ) := by exact_mod_cast hd
  have hM : 0<M := by dsimp [M]; positivity
  have hb : 0≤b := basisCost_nonneg U
  have hbc : b≤M := by
    have H := basisCost_upper U hU hd (by omega)
    have E : (n:ℝ)=(k:ℝ)+d := by exact_mod_cast hn.symm
    rw [E,add_sub_cancel_right] at H
    exact H
  have hw : 0≤w := div_nonneg hb hM.le
  have hw1 : w≤1 := (div_le_one hM).2 hbc
  have hW : 0≤w*(1-w) := mul_nonneg hw (sub_nonneg.mpr hw1)
  have hA : 0≤A := by dsimp [A]; positivity
  have hF : 0≤F := mul_nonneg hW (sq_nonneg _)
  have hYpos {s : ℝ} (hs : 0<s) : 0<Y s :=
    div_pos (mean_derivative_positive hd hs) (mean_positive hs)
  have hYlohi {s : ℝ} (hs : 0<s) : M/(1+s*M)≤Y s ∧ Y s≤M :=
    matched_mean_near_zero k d hs
  have hYrk {s : ℝ} (hs : 0<s) : Y s≤(d:ℝ)/s := matched_mean_le_rank_div k d hs
  have hReq {s : ℝ} (hs : 0<s) : R s = ridgeCost U J s :=
    frameP_logDerivative U J hJ hd hs
  have hRk {s : ℝ} (hs : 0<s) : R s≤(d:ℝ)/s :=
    (hReq hs).trans_le (physical_ridge_le_rank U J hJ hs)
  have hode (s : ℝ) : differential Z ((n:ℝ)-2*d+1) s = M*Z.eval s := by
    have H := congrArg (Polynomial.eval s) (mean_polynomial_ode k d)
    simp only [eval_add,eval_mul,eval_C,eval_X,eval_one] at H
    have heq : (n:ℝ)=(k:ℝ)+d := by exact_mod_cast hn.symm
    unfold differential
    rw [show (n:ℝ)-2*d+1+1=2+(k:ℝ)-d by rw [heq]; ring]
    simpa only [Z,M,add_comm s 1] using H
  have hridge {s : ℝ} (hs : 0<s) : b*P.eval s≤differential P ((n:ℝ)-2*d+1) s := by
    unfold differential
    rw [show (n:ℝ)-2*d+1+1=(n:ℝ)-2*d+2 by ring,add_comm]
    exact physical_ridge U hU J hJ hd s hs
  have hvnon {s : ℝ} (hs : 0<s) : 0≤v s := by
    let a := (n:ℤ)-2*d+1
    have ha : (a:ℝ)=(n:ℝ)-2*d+1 := by dsimp [a]; push_cast; rfl
    have K := wronskian_nonneg P Z a b M hM hbc (fun s hs => mean_positive hs)
      (fun s hs => frameP_derivative_nonneg U hU J hd hs.le)
      (fun s hs => (mean_derivative_positive hd hs).le)
      (by rw [ha]; exact fun _ hs => hridge hs) (by rw [ha]; exact fun s _ => hode s) hs
    have hm := mul_pos (frameP_pos U J hJ hs) (mean_positive (k:=k) (d:=d) hs)
    have HE : v s*(P.eval s*Z.eval s) =
        Z.eval s*P.derivative.eval s - w*P.eval s*Z.derivative.eval s := by
      dsimp [v,R,Y,logDerivative]
      change _ = _
      calc
        _ = Z.eval s*(P.derivative.eval s/P.eval s*P.eval s) -
            w*P.eval s*(Z.derivative.eval s/Z.eval s*Z.eval s) := by ring
        _ = _ := by
          have hp : P.eval s≠0 := (frameP_pos U J hJ hs).ne'
          have hz : Z.eval s≠0 := (mean_positive hs).ne'
          rw [div_mul_cancel₀ _ hp,div_mul_cancel₀ _ hz]
    apply nonneg_of_mul_nonneg_right _ hm
    change 0 ≤ (P.eval s*Z.eval s)*v s
    rw [mul_comm,HE]
    exact K
  have hd_v (s : ℝ) (hs : 0<s) : DifferentiableAt ℝ v s := by
    have h1 := (P.derivative.hasDerivAt s).div (P.hasDerivAt s) (frameP_pos U J hJ hs).ne'
    have h2 := (Z.derivative.hasDerivAt s).div (Z.hasDerivAt s) (mean_positive hs).ne'
    exact (h1.sub (h2.const_mul w)).differentiableAt
  have hL : 0<L := by dsimp [L]; linarith
  have hLt : L≤t := by dsimp [L]; linarith
  have hcont : ContinuousOn v (Icc L t) :=
    fun s hs => (hd_v s (hL.trans_le hs.1)).continuousAt.continuousWithinAt
  have hforce (s : ℝ) (hs : s∈Ioo L t) : F≤deriv v s+A*v s := by
    have hs0 := hL.trans hs.1
    have H := normalized_riccati P Z hs0 (frameP_pos U J hJ hs0)
      (mean_positive hs0) hM (hridge hs0) (hode s)
    change w*(1-w)*(Y s)^2 ≤ deriv v s +
      (R s+w*Y s+(1+((n:ℝ)-2*d+1+1)*s)/(s*(1+s)))*v s at H
    have h1 : M/(1+t*M)≤Y s := (div_le_div_of_nonneg_left hM.le
      (by positivity) (by nlinarith only [mul_le_mul_of_nonneg_right hs.2.le hM.le])).trans
        (hYlohi hs0).1
    have h2 : F≤w*(1-w)*(Y s)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h1 2) hW
    have h3 : (d:ℝ)/s≤(2*(d:ℝ))/t := by
      rw [show 2*(d:ℝ)/t = (d:ℝ)/L by dsimp [L]; ring]
      exact div_le_div_of_nonneg_left hD.le hL hs.1.le
    have h4 : (1+((n:ℝ)-2*d+1+1)*s)/(s*(1+s))≤2/t+((n:ℝ)+2) := by
      have hA0 : 0≤(n:ℝ)+2 := by positivity
      have haux : 1/s≤2/t := by
        rw [show 2/t=1/L by dsimp [L]; ring]
        exact one_div_le_one_div_of_le hL hs.1.le
      have hp : 0<s*(1+s) := by positivity
      calc
        _ ≤ (1/s+(n:ℝ)+2) := by
          apply (div_le_iff₀ hp).2
          have he : (1/s+((n:ℝ)+2))*(s*(1+s)) = (1+((n:ℝ)+2)*s)*(1+s) := by
            field_simp [hs0.ne']
          rw [←add_assoc] at he
          rw [he]
          nlinarith only [hs0, mul_nonneg hD.le hs0.le,hA0,
            mul_nonneg (mul_nonneg hA0 hs0.le) hs0.le]
        _ ≤ _ := by linarith only [haux]
    have h5 : R s+w*Y s+(1+((n:ℝ)-2*d+1+1)*s)/(s*(1+s))≤A := by
      dsimp [A]
      have hh : w*Y s≤Y s := by
        simpa using mul_le_mul_of_nonneg_right hw1 (hYpos hs0).le
      have he : (4*(d:ℝ)+2)/t = 2*(2*(d:ℝ)/t)+2/t := by ring
      rw [he]
      linarith only [(hRk hs0).trans h3,(hYrk hs0).trans h3,h4,hh]
    exact h2.trans (H.trans (add_le_add_right (mul_le_mul_of_nonneg_right h5 (hvnon hs0)) _))
  have H := forced_gap hLt hA hF (hvnon hL) hcont (fun s hs => hd_v s (hL.trans hs.1)) hforce
  let D := 4*(d:ℝ)+4+((n:ℝ)+2)*t
  have hD' : 0<D := by dsimp [D]; positivity
  have heq : F*(t-L)/(1+A*(t-L)) = F*t/D := by
    have hx : t-L=t/2 := by dsimp [L]; ring
    have e : 1+A*(t-L)=D/2 := by
      rw [hx]
      dsimp [A,D]
      field_simp [ht.ne']
      <;> ring
    rw [e,hx]
    field_simp [hD'.ne']
  rw [heq] at H
  let gap := w*(1-w)*(M*t)/((1+t*M)^2*D)
  have hg : 0≤gap := by dsimp [gap]; positivity
  have hh : gap*M=F*t/D := by
    dsimp only [gap,F]
    field_simp [hD'.ne',show 1+t*M≠0 by positivity]
    <;> ring
  have hfinal := (mul_le_mul_of_nonneg_left (hYlohi ht).2 hg).trans
    (hh ▸ H)
  change (w+gap)*Y t≤ridgeCost U J t
  rw [←hReq ht]
  dsimp only [v] at hfinal
  linarith only [hfinal]

end VolumePaper.Design
