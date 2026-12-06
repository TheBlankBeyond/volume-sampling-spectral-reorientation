import VolumePaper.FixedEndInverseFlatMean
import VolumePaper.FixedEndInverseVirtualUpper
import VolumePaper.FixedEndInverseVirtualLower

namespace VolumePaper.FixedEnd
open Finset Filter Matrix VolumePaper.Model
open scoped Topology
noncomputable section

private theorem inverse_trial_initial_parseval {r b : ℕ} (O : Square (r+b)) (hO : Orthogonal O) :
    Parseval (O.submatrix id (Fin.castAdd b)) := by
  ext i j
  have h := congrArg (fun A : Square (r+b) => A (i.castAdd b) (j.castAdd b)) hO
  change (Oᵀ*O) (i.castAdd b) (j.castAdd b)=_ at h
  change (Oᵀ*O) (i.castAdd b) (j.castAdd b)=(1 : Square r) i j
  rw [h]
  simp [Matrix.one_apply,Fin.ext_iff]

private theorem inverse_trial_approx {r l : ℕ} (a : Fin r → ℝ) (ha : ∀ j,0<a j)
    (s : ℝ) (hs : 0<s) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ i in atTop, (∀ j,s/((l+1+i:ℕ):ℝ)≤ε*a j) ∧
      ((r+(l+1+i):ℕ):ℝ)*(s/((l+1+i:ℕ):ℝ))≤(1+ε)*s := by
  have b : Tendsto (fun i : ℕ => ((l+1+i:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop.2 fun m => eventually_atTop.2 ⟨m,fun i h => by omega⟩)
  have z := tendsto_inv_atTop_zero.comp b
  have sml : Tendsto (fun i : ℕ => s/((l+1+i:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using z.const_mul s
  have all := Filter.eventually_all.mpr fun j : Fin r => sml.eventually_lt_const (mul_pos he (ha j))
  have term : Tendsto (fun i : ℕ => r*(s/((l+1+i:ℕ):ℝ))) atTop (𝓝 0) := by
    simpa using sml.const_mul (r:ℝ)
  filter_upwards [all,term.eventually_lt_const (mul_pos he hs)] with i hi ht
  refine ⟨fun j => (hi j).le,?_⟩
  have nz : ((l+1+i:ℕ):ℝ)≠0 := by positivity
  rw [Nat.cast_add r (l+1+i)]
  rw [add_mul,show ((l+1+i:ℕ):ℝ)*(s/((l+1+i:ℕ):ℝ))=s by field_simp [nz]]
  nlinarith only [ht]

/-- Convergence of the actual inverse-oriented physical residual for one
positive flat trial, with all physical subsets distinct throughout. -/
theorem inverse_positive_flat_x_limit {r l : ℕ} (a : Fin r → ℝ) (ha : ∀ j,0<a j)
    (s : ℝ) (hs : 0<s) :
    let n (i : ℕ) := r+(l+1+i)
    let w (i : ℕ) := inverseFlatSpectrum a (l+1+i) s
    Tendsto (fun i => x (fun j => (w i j)⁻¹) (n i-l)/(n i:ℝ)) atTop
      (𝓝 (inverseGame l s (diagonal (fun j => Real.sqrt (a j))))) := by
  let n (i : ℕ) := r+(l+1+i)
  let w (i : ℕ) := inverseFlatSpectrum a (l+1+i) s
  let v (i : ℕ) (j : Fin (n i)) := (w i j)⁻¹
  let B := diagonal (fun j => Real.sqrt (a j))
  let G := inverseGame l s B
  have npos (i) : 0<n i := by dsimp [n]; omega
  have ln (i) : l≤n i := by dsimp [n]; omega
  have ng : Tendsto n atTop atTop := tendsto_atTop.2 fun M =>
    eventually_atTop.2 ⟨M,fun i h => by dsimp [n]; omega⟩
  have vp (i j) : 0<v i j := inv_pos.mpr (inverse_flat_positive a ha s hs (by omega) j)
  let δ (j : ℕ) := 1/((j:ℝ)+2)
  have dp j : 0<δ j := by dsimp [δ]; positivity
  have d1 j : δ j<1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have d0 : Tendsto δ atTop (𝓝 0) := by
    have b : Tendsto (fun j : ℕ => (j:ℝ)+2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x:=(2:ℝ)))
    simpa [δ,one_div] using tendsto_inv_atTop_zero.comp b
  change Tendsto (fun i => x (v i) (n i-l)/(n i:ℝ)) atTop (𝓝 G)
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨t,hct,htG⟩ := exists_between hc
    have tD : Tendsto (fun j => t/(1+δ j)) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x:=t)).div
        ((tendsto_const_nhds (x:=(1:ℝ))).add d0) (by norm_num)
    obtain ⟨j,hj⟩ := (tD.eventually_const_lt hct).exists
    filter_upwards [inverse_trial_approx (l:=l) a ha s hs (dp j),
      inverse_virtual_lower n ng s hs B t htG] with i he cv
    obtain ⟨U,up,low⟩ := cv
    let e : Fin r ↪ Fin (n i) := Fin.castAddEmb (l+1+i)
    obtain ⟨O,hO,hU⟩ := extend_parseval e U up
    have su : O.submatrix id (Fin.castAdd (l+1+i))=U := by ext p q; exact hU p q
    apply hj.trans_le
    apply (le_div_iff₀ (by exact_mod_cast npos i)).mpr
    apply x_lower_of_orientation (Nat.sub_le _ _) (v i) (vp i) O hO
    intro I hI
    let J := Iᶜ
    have nc : J.card=l := by
      change Iᶜ.card=l
      rw [card_compl,Fintype.card_fin,hI]
      have := ln i
      omega
    let f : Fin l ≃ J := (Fintype.equivFinOfCardEq (by simpa using nc)).symm
    let emb : Fin l ↪ Fin (n i) := ⟨(Subtype.val : J → Fin (n i)) ∘ f,Subtype.val_injective.comp f.injective⟩
    have b := inverse_flat_residual_compare (by omega : 0<l+1+i) a ha s hs (δ j) (dp j).le (d1 j)
      he.1 he.2 O hO J f
    dsimp only at b
    rw [su,show Jᶜ=I by simp [J]] at b
    have f' := div_le_div_of_nonneg_right (low emb).le (by positivity : 0≤1+δ j)
    exact (le_div_iff₀ (by exact_mod_cast npos i)).mp (f'.trans b.1)
  · intro c hc
    obtain ⟨t,hGt,htc⟩ := exists_between hc
    have tD : Tendsto (fun j => t/(1-δ j)) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x:=t)).div
        ((tendsto_const_nhds (x:=(1:ℝ))).sub d0) (by norm_num)
    obtain ⟨j,hj⟩ := (tD.eventually_lt_const htc).exists
    filter_upwards [inverse_trial_approx (l:=l) a ha s hs (dp j),
      inverse_virtual_uniform_upper n npos ln ng s hs B t hGt] with i he cv
    obtain ⟨O,hO,I,_,eq,lo⟩ := universal_maximin_attained (Nat.sub_le (n i) l) (v i) (vp i)
    let U : RMat (n i) r := O.submatrix id (Fin.castAdd (l+1+i))
    obtain ⟨e,up⟩ := cv U (inverse_trial_initial_parseval O hO)
    let J := univ.map e
    have nJ : J.card=l := by simp [J]
    let f : Fin l ≃ J := Equiv.ofBijective (fun j => ⟨e j,mem_map.mpr ⟨j,mem_univ _,rfl⟩⟩)
      ⟨fun x y h => e.injective (congrArg (fun z : J => z.val) h),fun z => by
        obtain ⟨j,_,hj⟩ := mem_map.mp z.property
        exact ⟨j,Subtype.ext hj⟩⟩
    have hJ : Jᶜ.card=n i-l := by rw [card_compl,Fintype.card_fin,nJ]
    have phys := inverse_flat_residual_compare (by omega : 0<l+1+i) a ha s hs (δ j) (dp j).le (d1 j)
      he.1 he.2 O hO J f
    have p : 0<1-δ j := sub_pos.mpr (d1 j)
    calc
      x (v i) (n i-l)/(n i:ℝ) ≤ residual (orientation (v i) O) Jᶜ/(n i:ℝ) :=
        div_le_div_of_nonneg_right (eq ▸ lo _ hJ) (Nat.cast_nonneg _)
      _ ≤ inverseRidge s B ((Real.sqrt (n i:ℝ) • U).submatrix e id)/(1-δ j) := phys.2
      _ < t/(1-δ j) := div_lt_div_of_pos_right up p
      _ < c := hj

#print axioms inverse_positive_flat_x_limit

/-- The actual positive inverse spectra with fixed finite spikes and a
flat positive background attain the exact inverse trial in the limit. -/
theorem inverse_positive_flat_trial {r l : ℕ} (hl : 0<l) (a : Fin r → ℝ) (ha : ∀ j,0<a j)
    (s : ℝ) (hs : 0<s) :
    let n (i : ℕ) := r+(l+1+i)
    let v (i : ℕ) (j : Fin (n i)) := (inverseFlatSpectrum a (l+1+i) s j)⁻¹
    let T := inverseGame l s (diagonal (fun j => Real.sqrt (a j)))*
      trialCoefficientAt a s l/trialCoefficientAt a s (l-1)
    Tendsto (fun i => rho (v i) (n i-l)) atTop (𝓝 T) ∧
      ∀ ε>0, ∀ᶠ n : ℕ in atTop, C n (n-l)<T+ε := by
  let n (i : ℕ) := r+(l+1+i)
  let w (i : ℕ) := inverseFlatSpectrum a (l+1+i) s
  let v (i : ℕ) (j : Fin (n i)) := (w i j)⁻¹
  let G := inverseGame l s (diagonal (fun j => Real.sqrt (a j)))
  let T := G*trialCoefficientAt a s l/trialCoefficientAt a s (l-1)
  have wp i j : 0 < w i j := inverse_flat_positive a ha s hs (by omega) j
  have fit i : l<n i := by dsimp [n]; omega
  have xlim := inverse_positive_flat_x_limit (l:=l) a ha s hs
  have add : Tendsto (fun i : ℕ => l+i) atTop atTop :=
    tendsto_atTop.2 fun B => eventually_atTop.2 ⟨B,fun i h => by omega⟩
  have coef j : Tendsto (fun i => elementary (w i) j) atTop (𝓝 (trialCoefficientAt a s j)) := by
    have t := (inverse_flat_coefficient_limit a ha s hs j).comp add
    apply t.congr
    intro i
    have e : l+i+1=l+1+i := by omega
    change elementary (inverseFlatSpectrum a (l+i+1) s) j = elementary (inverseFlatSpectrum a (l+1+i) s) j
    rw [e]
  have nz : trialCoefficientAt a s (l-1)≠0 := (trial_coefficient_positive a ha s hs (l-1)).ne'
  have y0 : Tendsto (fun i => elementary (w i) l/elementary (w i) (l-1)) atTop
      (𝓝 (trialCoefficientAt a s l/trialCoefficientAt a s (l-1))) :=
    (coef l).div (coef (l-1)) nz
  have plus : Tendsto (fun i : ℕ => ((n i-l:ℕ):ℝ)+1) atTop atTop := by
    have a : Tendsto (fun i => n i-l) atTop atTop :=
      tendsto_atTop.2 fun B => eventually_atTop.2 ⟨B,fun i h => by dsimp [n]; omega⟩
    exact (tendsto_natCast_atTop_atTop.comp a).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  have yy : Tendsto (fun i : ℕ => (n i:ℝ)/(((n i-l:ℕ):ℝ)+1)) atTop (𝓝 1) := by
    have t := (tendsto_const_nhds (x:=(1:ℝ))).add
      ((tendsto_const_nhds (x:=(l:ℝ)-1)).div_atTop plus)
    simp only [add_zero] at t
    apply t.congr
    intro i
    have z : (n i:ℝ)=((n i-l:ℕ):ℝ)+(l:ℝ) := by rw [Nat.cast_sub (fit i).le]; ring
    have p : 0<((n i-l:ℕ):ℝ)+1 := by positivity
    rw [z]
    field_simp [p.ne']
    ring
  have best : Tendsto (fun i => rho (v i) (n i-l)) atTop (𝓝 T) := by
    have t := xlim.mul (yy.mul y0)
    change Tendsto _ _ (𝓝 (G*(1*(trialCoefficientAt a s l/trialCoefficientAt a s (l-1))))) at t
    rw [one_mul,←mul_div_assoc] at t
    apply t.congr
    intro i
    change (x (v i) (n i-l)/(n i:ℝ))*
      ((n i:ℝ)/(((n i-l:ℕ):ℝ)+1)*(elementary (w i) l/elementary (w i) (l-1)))=
      rho (fun j => (w i j)⁻¹) (n i-l)
    rw [inverse_rho_from_mean hl (fit i).le (w i) (wp i)]
    rw [div_mul_div_comm]
  refine ⟨best,fun ε he => ?_⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp (best.eventually_lt_const (lt_add_of_pos_right T he))
  apply eventually_atTop.mpr
  refine ⟨n M,fun N hn => ?_⟩
  let t := N-(r+(l+1))
  have eq : n t=N := by dsimp [n,t] at *; omega
  rw [←eq]
  have hC := universal_C_le_rho (show n t-l<n t by have := fit t; omega) (v t)
    (fun j => inv_pos.mpr (wp t j))
  exact hC.trans_lt (hM t (by dsimp [n,t] at *; omega))

#print axioms inverse_positive_flat_trial

end
end VolumePaper.FixedEnd
