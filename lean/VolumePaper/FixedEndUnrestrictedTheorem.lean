import VolumePaper.FixedEndInverseLimit
import VolumePaper.FixedEndInverseScale
import VolumePaper.FixedEndDirectOriginal
import VolumePaper.FixedEndSupportGames

namespace VolumePaper.FixedEnd
open Filter Finset Matrix VolumePaper.Model VolumePaper.Design
open scoped Topology Classical
noncomputable section

theorem zero_rank_inverse_game (l : ℕ) (s : ℝ) (hs : 0<s) (B : Square 0) :
    inverseGame l s B=(l:ℝ)/s := by
  have payoff (X : RMat l 0) : inverseRidge s B X=(l:ℝ)/s := by
    have zero : (X*B)*(X*B)ᵀ=0 := by ext; simp [Matrix.mul_apply]
    rw [inverseRidge,zero,add_zero,inv_smul_real _ hs.ne' (by simp),inv_one,
      trace_smul,trace_one,Fintype.card_fin,smul_eq_mul]
    ring
  apply EReal.coe_eq_coe_iff.mp
  rw [inverse_game_real s hs]
  have score (m : ℕ) (p : Fin m→ℝ) (W : RMat m 0) (hp : Isotropic p W) :
      (⨅ f : Fin l→Fin m,(inverseRidge s B (W.submatrix f id):EReal))=↑((l:ℝ)/s) := by
    have hh : 0<m := by
      by_contra! h
      have := hp.mass
      have e : m=0 := by omega
      subst m
      simp at this
    letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hh
    simp [payoff]
  apply le_antisymm
  · apply sSup_le
    rintro z ⟨m,p,W,_,hp,rfl⟩
    rw [score _ _ _ hp]
  · obtain ⟨_,m,p,W,hp,rfl⟩ := designValues_nonempty 0
    rw [←score _ _ _ hp]
    exact le_sSup ⟨m,p,W,Set.mem_univ _,hp,rfl⟩

theorem direct_trial_set_unit_dust (l : ℕ) :
    {z | ∃ (r : ℕ) (a : Fin r→ℝ) (s : ℝ),(∀ j,0<a j) ∧ 0<s ∧ z=directTrialAt a s l} =
    {z | ∃ (r : ℕ) (a : Fin r→ℝ),(∀ j,0<a j) ∧ z=directTrialAt a 1 l} := by
  ext z
  constructor
  · rintro ⟨r,a,s,ha,hs,rfl⟩
    exact ⟨r,fun j => a j/s,fun j => div_pos (ha j) hs,by
      rw [direct_trial_scale a ha s hs, direct_trial_scale _ (fun j => div_pos (ha j) hs) 1 one_pos]
      simp⟩
  · rintro ⟨r,a,ha,rfl⟩
    exact ⟨r,a,1,ha,one_pos,rfl⟩

theorem inverse_trial_set_unit_dust {l : ℕ} (hl : 0<l) :
    inverseTrialValues l Set.univ =
      {z | ∃ (r : ℕ) (a : Fin r→ℝ),(∀ j,0<a j) ∧ z=inverseTrialAt a 1 l} := by
  ext z
  constructor
  · rintro ⟨r,a,s,_,ha,hs,rfl⟩
    exact ⟨r,fun j => a j/s,fun j => div_pos (ha j) hs,inverse_trial_scale a ha s hs hl⟩
  · rintro ⟨r,a,ha,rfl⟩
    exact ⟨r,a,1,Set.mem_univ _,ha,one_pos,rfl⟩

/-- Theorem 11.1. Both unrestricted physical limits over arbitrary positive
spectra, the exact trial formulas at any rank and positive dust mass, both
support reductions and realizations by the prescribed physical flat trials. -/
theorem unrestricted_limits {l : ℕ} (hl : 0<l) :
    let directValues :=
      {z | ∃ (r : ℕ) (a : Fin r→ℝ) (s : ℝ),(∀ j,0<a j) ∧ 0<s ∧ z=directTrialAt a s l}
    let inverseValues := inverseTrialValues l Set.univ
    Tendsto (fun n : ℕ => C n l) atTop (𝓝 (sInf directValues)) ∧
    Tendsto (fun n : ℕ => C n (n-l)) atTop (𝓝 (sInf inverseValues)) ∧
    directValues={z | ∃ (r : ℕ) (a : Fin r→ℝ),(∀ j,0<a j) ∧ z=directTrialAt a 1 l} ∧
    inverseValues={z | ∃ (r : ℕ) (a : Fin r→ℝ),(∀ j,0<a j) ∧ z=inverseTrialAt a 1 l} ∧
    (∀ (r : ℕ),0<r → ∀ (D B : Square r) (s : ℝ),0<s →
      (extendedDesign l D =
        supportGame (fun X : RMat l r =>
          let M := D+Xᵀ*X
          if M.PosDef then (M⁻¹.trace:EReal) else ⊤) (Set.Iic ((r+1).choose 2)) ∧
       inverseGame l s B =
        (supportGame (fun X : RMat l r => (inverseRidge s B X:EReal))
          (Set.Iic ((r+1).choose 2+1))).toReal)) ∧
    (∀ (r : ℕ) (a : Fin r→ℝ),(∀ j,0<a j) → ∀ s : ℝ,0<s →
      (∃ B : ℕ,l<r+B ∧ 0<B ∧
        Tendsto (fun t : ℕ => rho (inverseFlatSpectrum a (B+t) s) l)
          atTop (𝓝 (directTrialAt a s l))) ∧
      Tendsto (fun t : ℕ =>
        rho (fun j => (inverseFlatSpectrum a (l+1+t) s j)⁻¹) (r+(l+1+t)-l))
        atTop (𝓝 (inverseTrialAt a s l))) := by
  refine ⟨unrestricted_direct_limit hl,unrestricted_inverse_limit hl,direct_trial_set_unit_dust l,
    inverse_trial_set_unit_dust hl,?_,?_⟩
  · intro r hr D B s hs
    refine ⟨direct_support_game hr D,?_⟩
    unfold inverseGame
    rw [inverse_support_game hr]
  · intro r a ha s hs
    exact ⟨direct_positive_flat_trial_original hl a ha s hs,(inverse_positive_flat_trial hl a ha s hs).1⟩

#print axioms zero_rank_inverse_game
#print axioms unrestricted_limits
end
end VolumePaper.FixedEnd
