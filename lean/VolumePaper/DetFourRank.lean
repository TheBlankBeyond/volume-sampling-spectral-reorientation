import VolumePaper.DetFourProjectedBound
import VolumePaper.Recursion

namespace VolumePaper.DetFour
open VolumePaper.Model Matrix Finset
open scoped BigOperators
noncomputable section

private theorem supported_step {n : ℕ} (q p P g : Fin n → ℝ) (d D x : ℝ)
    (hd : 1<d) (hD : d≤D) (hx : 0<x) (hq : ∀ i, 0≤q i) (hp : ∀ i, 0≤p i)
    (hP : ∀ i, 0≤P i) (qs : ∑ i, q i=1) (ps : ∑ i, p i=1) (ds : ∑ i, P i≤D)
    (zero : ∀ i, q i=0 → p i=0) (pos : ∀ i, 0<q i → 0<P i)
    (st : ∀ i, 0<q i → d*x*q i=x*p i+(d-1)*q i*g i)
    (pr : ∀ i, 0<q i → g i ≤ 1-p i/P i) :
    D*x ≤ D-1 := by
  classical
  let S := univ.filter (fun i => 0<q i)
  let e := (Fintype.equivFin S).symm
  let z (j : Fin (Fintype.card S)) : Fin n := (e j).val
  have hs (j) : 0<q (z j) := (mem_filter.mp (e j).property).2
  have sum_eq (v : Fin n → ℝ) : ∑ j, v (z j) = ∑ i ∈ S, v i := by
    exact (e.sum_comp (fun j : S => v j)).trans (sum_coe_sort S v)
  have omitted (i) (hi : i ∉ S) : q i=0 := by
    apply le_antisymm _ (hq i)
    simpa [S] using hi
  have sq' : ∑ i ∈ S, q i = 1 := by
    rw [←qs]
    exact sum_subset (subset_univ _) (fun i _ h => omitted i h)
  have sp' : ∑ i ∈ S, p i = 1 := by
    rw [←ps]
    exact sum_subset (subset_univ _) (fun i _ h => zero i (omitted i h))
  have sP' := (sum_le_sum_of_subset_of_nonneg (f:=P) (subset_univ S) (fun i _ _ => hP i)).trans ds
  exact VolumePaper.fourth_power_step (fun j => q (z j)) (fun j => p (z j)) (fun j => P (z j))
    (fun j => g (z j)) d D x hd hD hx hs (fun j => hp _) (fun j => pos _ (hs j))
    ((sum_eq q).trans sq') ((sum_eq p).trans sp') ((sum_eq P).le.trans sP')
    (fun j => st _ (hs j)) (fun j => pr _ (hs j))

/-- The sharp one-rank loss applies to the actual extremal physical
determinant tensor for either admissible dimension ceiling. -/
theorem maximum_step {n d : ℕ} (hd : 0<d) (hdn : d≤n) (D : ℝ)
    (hl : (d:ℝ)+1≤D) (hu : (min (n+1) ((d+2).choose 2) : ℕ) ≤ D) :
    D * maximum (n+1) (d+1) ≤ (D-1) * maximum n d := by
  let a := maximum (n+1) (d+1)
  let b := maximum n d
  let r : ℝ := d+1
  have hr : r = ((d+1:ℕ):ℝ) := by simp [r]
  have dr : r-1=(d:ℝ) := by simp [r]
  have hdp : (0:ℝ)<d := by exact_mod_cast hd
  have hrp : 1<r := by change 1<(d:ℝ)+1; linarith
  have hrl : 0<r := by linarith
  have ha : 0<a := maximum_pos (by omega) (by omega)
  have hb : 0<b := maximum_pos hd hdn
  obtain ⟨X,f,hX,hunit,_,heuler,hst⟩ := maximum_equations (n:=n+1) (d:=d+1) (by omega) (by omega)
  let p := mass X
  let E := energy (d+1) p
  let F := r * E
  let Q (i) := siteEnergy (d+1) p i
  let Z (i) := siteTail (d+1) p f i
  have hE : 0<E := normalizer_pos X hX
  have hF : 0<F := mul_pos hrl hE
  have hQ (i) : 0≤Q i := sum_nonneg (fun j _ => by split_ifs <;> positivity)
  have hZ (i) : 0≤Z i := sum_nonneg (fun j _ => by split_ifs <;> positivity)
  have heul (i) : adjointSlot (d+1) p f i = (a*F)*f i := by
    simpa only [F,hr] using heuler i
  have heq (i) : a*(r*Q i)=Z i+(a*F)*f i^2 := by simpa only [F,hr] using hst i
  have hmem : f ∈ quadratics X := by
    have he : f = (a*F)⁻¹ • adjointSlot (d+1) p f := by
      ext i
      simp only [Pi.smul_apply,smul_eq_mul,heul,←mul_assoc,inv_mul_cancel₀ (mul_pos ha hF).ne',one_mul]
    rw [he]
    exact (quadratics X).smul_mem _ (adjoint_mem X f)
  obtain ⟨w,repr,hsq,htr⟩ := coordinate_projection (quadratics X)
  let P (i) := w i i
  have hP (i) : 0≤P i := (sum_nonneg (fun j _ => sq_nonneg (w i j))).trans_eq (hsq i)
  have htr' : ∑ i, P i ≤ D :=
    htr.le.trans ((by exact_mod_cast quadratic_dim X : (Module.finrank ℝ (quadratics X):ℝ) ≤
      (min (n+1) ((d+2).choose 2):ℕ)).trans hu)
  have hzero (i) (h : Q i=0) : f i^2=0 := by
    have ht := heq i
    rw [h,mul_zero,mul_zero] at ht
    rcases (sq_nonneg (f i)).eq_or_lt with hz|hp
    · exact hz.symm
    · linarith only [ht,hZ i,mul_pos (mul_pos ha hF) hp]
  have hpi (i) (h : 0<Q i) : 0<P i := by
    by_contra! hbad
    have hz := le_antisymm hbad (hP i)
    have hn (H : Labels (n+1)) (hH : H.card=d) : flatten p i H = 0 := by
      by_contra hnon
      have hw := coordinate_positive w i (hsq i) (fun j => flatten p j H)
        (repr i _ (flatten_mem_quadratics X H hH)) hnon
      exact hw.not_ge hbad
    have hzQ : Q i = 0 := by
      apply sum_eq_zero
      intro J hJ
      by_cases hi : i ∈ J
      · have hh : (J.erase i).card=d := by rw [card_erase_of_mem hi,mem_layer.mp hJ]; omega
        have hh' := hn (J.erase i) hh
        simp only [flatten,notMem_erase,if_false,insert_erase hi] at hh'
        simp [hi,hh']
      · simp [hi]
    exact h.ne' hzQ
  have hqsum : ∑ i, Q i / F = 1 := by
    rw [←sum_div]
    have hs := sum_site_energy (d+1) p
    change (∑ i, Q i)=_ at hs
    rw [←hr] at hs
    rw [hs,div_self hF.ne']
  let x := a/b
  let q (i) := Q i/F
  let g (i) := Z i/(b*((d:ℝ)*Q i))
  have hqp (i) (hq : 0<q i) : 0<Q i := (div_pos_iff_of_pos_right hF).mp hq
  have st (i) (hq : 0<q i) : r*x*q i = x*(f i)^2 + (r-1)*q i*g i := by
    have hQi := hqp i hq
    dsimp only [x,q,g]
    rw [dr]
    field_simp [hb.ne',hF.ne',hQi.ne',hdp.ne']
    linear_combination heq i
  have pr (i) (hq : 0<q i) : g i ≤ 1-(f i)^2/P i := by
    have hp := hqp i hq
    exact (div_le_iff₀ (mul_pos hb (mul_pos hdp hp))).mpr (by
      rw [mul_comm]
      exact projected_tail_bound hd hdn X f hmem hunit i hp (w i) (repr i) (hsq i) (hpi i hp))
  have hstep := supported_step q (fun i => f i^2) P g r D x hrp hl (div_pos ha hb)
    (fun i => div_nonneg (hQ i) hF.le) (fun _ => sq_nonneg _) hP hqsum hunit htr'
    (fun i h => hzero i ((div_eq_zero_iff.mp h).resolve_right hF.ne'))
    (fun i h => hpi i (hqp i h)) st pr
  change D*(a/b) ≤ D-1 at hstep
  rw [← mul_div_assoc] at hstep
  exact (div_le_iff₀ hb).mp hstep

end
end VolumePaper.DetFour

