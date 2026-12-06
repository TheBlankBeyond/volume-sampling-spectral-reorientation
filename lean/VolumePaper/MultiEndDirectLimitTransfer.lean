import VolumePaper.MultiEndSharpOmissionScaling
import VolumePaper.MultiEndDirectScoreAssembly

namespace VolumePaper.MultiEnd
open Real Finset Filter VolumePaper.Model
open scoped Topology BigOperators

theorem normalized_direct_units {k m : ℕ} (v : Fin (k+m)→ℝ) (vp : ∀i,0<v i) (mp : 0<m)
    (norm : elementary v (k+1)=elementary v k) {S : ℝ} (sp : 0<S) (kp : 0<k) :
    (k:ℝ)/((k:ℝ)+1)*(x v k/(sqrt (k:ℝ)*S))=sqrt (k:ℝ)*rho v k/S := by
  have ep := (universal_elementary_positive (by omega : k≤k+m) v vp).ne'
  have yk : y v k=(k:ℝ)+1 := by unfold y; rw [norm]; field_simp
  have uk : 0<(k:ℝ) := by exact_mod_cast kp
  have sk : 0<sqrt (k:ℝ) := sqrt_pos.mpr uk
  rw [rho,yk]
  field_simp
  nlinarith only [sq_sqrt uk.le,congrArg (fun t : ℝ=>t*x v k) (sq_sqrt uk.le)]

/-- Remove the common physical error terms without assuming that the
normalized tail mass or the bridge contribution converges. -/
theorem direct_fixed_loss_transfer {k q m : ℕ→ℕ} (v : (n : ℕ)→Fin (k n+m n)→ℝ)
    (vp : ∀n i,0<v n i) (norm : ∀n,elementary (v n) (k n+1)=elementary (v n) (k n))
    (grow : Tendsto k atTop atTop) (mp : ∀ᶠn in atTop,0<m n)
    {S T B E F coeff tail error null : ℕ→ℝ} {d h p ε η τ K K₀ z : ℝ}
    (dn : 0≤d) (hp : 0<h) (en : 0≤ε) (ηn : 0≤η) (tn : 0≤τ) (Kn : 0≤K) (hn : 0≤K₀)
    (ratio : Tendsto (fun n=>sqrt (q n:ℝ)/sqrt (k n:ℝ)) atTop (𝓝 1))
    (fac : Tendsto F atTop (𝓝 p)) (discard : Tendsto tail atTop (𝓝 0))
    (small : Tendsto error atTop (𝓝 0)) (loss : Tendsto (fun n=>null n/sqrt (k n:ℝ)) atTop (𝓝 0))
    (bounds : ∀ᶠn in atTop,1≤S n ∧ 0≤F n ∧ 0≤tail n ∧ 0≤error n ∧ 0≤null n ∧
      S n-ε-tail n≤T n ∧ (F n-1)*T n≤B n ∧ E n≤η+error n ∧ coeff n≤K)
    (price : ∀ᶠn in atTop,d*(h*sqrt (q n:ℝ))*(T n+B n-E n-τ*coeff n)-K₀-null n≤x (v n) (k n))
    (below : z<d*h*(p*(1-ε)-η-τ*K)) :
    ∀ᶠn in atTop,z≤sqrt (k n:ℝ)*rho (v n) (k n)/S n := by
  let Z (i) := F i*(1-ε-tail i)-η-error i-τ*K
  let P (i) := (k i:ℝ)/((k i:ℝ)+1)
  let Q (i) := d*h*(sqrt (q i:ℝ)/sqrt (k i:ℝ))*Z i-K₀/sqrt (k i:ℝ)-null i/sqrt (k i:ℝ)
  have kg := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp grow
  have sg := tendsto_sqrt_atTop.comp kg
  have pk : Tendsto P atTop (𝓝 1) := by
    have inv : Tendsto (fun i=>(1:ℝ)/((k i:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (kg.atTop_add tendsto_const_nhds)
    have base : Tendsto (fun i=>1-1/((k i:ℝ)+1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub inv
    apply base.congr
    intro i; dsimp [P]; field_simp; ring
  have zl : Tendsto Z atTop (𝓝 (p*(1-ε)-η-τ*K)) := by
    simpa only [Z,sub_zero] using ((((fac.mul ((tendsto_const_nhds (x:=1-ε)).sub discard)).sub_const η).sub small).sub_const (τ*K))
  have ql : Tendsto Q atTop (𝓝 (d*h*(p*(1-ε)-η-τ*K))) := by
    simpa only [Q,mul_one,sub_zero] using (((ratio.const_mul (d*h)).mul zl).sub
      (show Tendsto (fun n=>K₀/sqrt (k n:ℝ)) atTop (𝓝 0) from tendsto_const_nhds.div_atTop sg)).sub loss
  have pl : Tendsto (fun i=>P i*Q i) atTop (𝓝 (d*h*(p*(1-ε)-η-τ*K))) := by simpa using pk.mul ql
  filter_upwards [pl.eventually_const_lt below,grow.eventually_gt_atTop 0,mp,bounds,price] with n low kp pm data main
  obtain ⟨s1,fn,ta,er,nul,ret,prem,ee,co⟩ := data
  have sp := zero_lt_one.trans_le s1
  have kr : 0<(k n:ℝ) := by exact_mod_cast kp
  have sk := sqrt_pos.mpr kr
  have pay : (K₀+null n)/(sqrt (k n:ℝ)*S n)≤K₀/sqrt (k n:ℝ)+null n/sqrt (k n:ℝ) := by
    rw [←add_div,←div_div]
    exact div_le_self (div_nonneg (add_nonneg hn nul) sk.le) s1
  have retained : S n*(1-ε-tail n)≤T n := by
    have am := mul_le_mul_of_nonneg_left s1 (add_nonneg en ta)
    linarith only [ret,am]
  have erase := mul_le_mul_of_nonneg_left s1 (add_nonneg (add_nonneg ηn er) (mul_nonneg tn Kn))
  have group : S n*Z n≤T n+B n-E n-τ*coeff n := by
    dsimp only [Z]
    nlinarith only [mul_le_mul_of_nonneg_left retained fn,prem,ee,erase,mul_le_mul_of_nonneg_left co tn]
  have ind := mul_le_mul_of_nonneg_left group (mul_nonneg dn (mul_nonneg hp.le (sqrt_nonneg (q n:ℝ))))
  have unit : Q n≤x (v n) (k n)/(sqrt (k n:ℝ)*S n) := by
    have lim := div_le_div_of_nonneg_right (show
      d*(h*sqrt (q n:ℝ))*(S n*Z n)-(K₀+null n)≤x (v n) (k n) from by linarith only [ind,main])
      (mul_nonneg sk.le sp.le)
    have expr : (d*(h*sqrt (q n:ℝ))*(S n*Z n)-(K₀+null n))/(sqrt (k n:ℝ)*S n)=
        d*h*(sqrt (q n:ℝ)/sqrt (k n:ℝ))*Z n-(K₀+null n)/(sqrt (k n:ℝ)*S n) := by field_simp
    dsimp only [Q]
    rw [expr] at lim
    linarith only [lim,pay]
  have pp : 0≤P n := by dsimp [P]; positivity
  exact low.le.trans ((mul_le_mul_of_nonneg_left unit pp).trans_eq (normalized_direct_units (v n) (vp n) pm (norm n) sp kp))

#print axioms direct_fixed_loss_transfer
end VolumePaper.MultiEnd
