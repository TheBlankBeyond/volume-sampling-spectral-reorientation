import VolumePaper.FixedEndInverseFlatPhysical
import VolumePaper.FixedEndTrialScale

namespace VolumePaper.FixedEnd
open Filter Finset VolumePaper.Model VolumePaper.SpikeEnd
open scoped Topology
noncomputable section

theorem inverse_flat_coefficient_limit {r : ℕ} (a : Fin r → ℝ) (ha : ∀ j,0<a j)
    (s : ℝ) (hs : 0<s) (j : ℕ) :
    Tendsto (fun b : ℕ => elementary (inverseFlatSpectrum a (b+1) s) j) atTop
      (𝓝 (trialCoefficientAt a s j)) := by
  let A (i : Fin r) := a i/s
  let n b := r+(b+1)
  let w b := inverseFlatSpectrum A (b+1) 1
  let e (b : ℕ) : Fin r ↪ Fin (n b) := Fin.castAddEmb (b+1)
  let d (i : Fin r) := (A i)⁻¹
  have aP i : 0<A i := div_pos (ha i) hs
  have wP b i : 0<w b i := inverse_flat_positive A aP 1 zero_lt_one (by omega) i
  have en (b : ℕ) : (univ.map (e b))ᶜ=univ.map (Fin.natAddEmb r) := by
    ext i
    constructor
    · intro hi
      have lower : r ≤ i.val := by
        by_contra bad
        exact (mem_compl.mp hi) (Finset.mem_map.mpr ⟨⟨i.val,lt_of_not_ge bad⟩,mem_univ _,Fin.ext rfl⟩)
      have ilt : i.val<r+(b+1) := i.isLt
      refine Finset.mem_map.mpr ⟨⟨i.val-r,by omega⟩,mem_univ _,Fin.ext ?_⟩
      change r+(i.val-r)=i.val
      omega
    · intro hi
      obtain ⟨b',_,hh⟩ := Finset.mem_map.mp hi
      apply mem_compl.mpr
      intro hh'
      obtain ⟨r',_,eq⟩ := Finset.mem_map.mp hh'
      have x := congrArg Fin.val hh
      have y := congrArg Fin.val eq
      change r+b'.val=i.val at x
      change r'.val=i.val at y
      have := r'.isLt
      omega
  have wcap (b : ℕ) (i : Fin (n b)) (hi : i ∈ (univ.map (e b))ᶜ) :
      w b i=((b+1:ℕ):ℝ)⁻¹ := by
    rw [en] at hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hi
    change inverseFlatSpectrum A (b+1) 1 (x.natAdd r) = _
    simp [inverseFlatSpectrum,one_div]
  have wn b : (∑ i ∈ (univ.map (e b))ᶜ,w b i)=1 := by
    have p : ((b+1:ℕ):ℝ)≠0 := by positivity
    rw [sum_congr rfl (wcap b),sum_const,card_compl,card_map,card_univ,Fintype.card_fin,
      Fintype.card_fin,Nat.add_sub_cancel_left,nsmul_eq_mul,mul_inv_cancel₀ p]
  have t : Tendsto (fun b : ℕ => ((b+1:ℕ):ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop.2 fun o => eventually_atTop.2 ⟨o,fun b h => by omega⟩))
  have wh b i : w b (e b i)=A i := by
    change inverseFlatSpectrum A (b+1) 1 (i.castAdd (b+1))=A i
    simp [inverseFlatSpectrum]
  have hd i : Tendsto (fun b => (w b (e b i))⁻¹) atTop (𝓝 (d i)) := by
    simp only [wh,d]
    exact tendsto_const_nhds
  have lim := factored_coefficient_limit n w e wP wn _ t
    (fun b i h => (wcap b i h).le) d hd j
  have he b : (∏ i∈univ.map (e b),w b i)=∏ i,A i := by rw [prod_map]; simp [wh]
  have norm := lim.mul_const (∏ i,A i)
  have tr := trial_coefficient_reciprocal A (fun i => (aP i).ne') j
  rw [←mul_comm,←tr] at norm
  have unit : Tendsto (fun b => elementary (w b) j) atTop (𝓝 (trialCoefficient A j)) := by
    apply norm.congr
    intro b
    dsimp only
    rw [he,div_mul_cancel₀ _ (prod_pos (fun i (_ : i∈univ) => aP i)).ne']
  have full := unit.const_mul (s^j)
  rw [←trial_coefficient_scale a s hs j] at full
  apply full.congr
  intro b
  rw [←universal_elementary_scale]
  congr 1
  funext i
  refine Fin.addCases (fun z => ?_) (fun z => ?_) i
  · simp [w,inverseFlatSpectrum,A,mul_div_cancel₀ _ hs.ne',mul_comm s]
  · simp [w,inverseFlatSpectrum,div_eq_mul_inv]

#print axioms inverse_flat_coefficient_limit

end
end VolumePaper.FixedEnd
