import VolumePaper.FixedEndInverseFlatLimit

namespace VolumePaper.FixedEnd
open Filter Finset Matrix VolumePaper.Model
open scoped Topology
noncomputable section

def inverseTrialAt {r : ℕ} (a : Fin r → ℝ) (s : ℝ) (l : ℕ) : ℝ :=
  inverseGame l s (diagonal (fun j => Real.sqrt (a j)))*
      trialCoefficientAt a s l/trialCoefficientAt a s (l-1)

def inverseTrialValues (l : ℕ) (R : Set ℕ) : Set ℝ :=
  {z | ∃ (r : ℕ) (a : Fin r → ℝ) (s : ℝ), r ∈ R ∧ (∀ j,0<a j) ∧ 0<s ∧ z=inverseTrialAt a s l}

def inverseInfimum (l : ℕ) (R : Set ℕ) : ℝ := sInf (inverseTrialValues l R)

theorem inverse_game_nonnegative {r : ℕ} (l : ℕ) (s : ℝ) (hs : 0<s) (B : Square r) :
    0 ≤ inverseGame l s B := by
  unfold inverseGame
  apply EReal.toReal_nonneg
  obtain ⟨_,m,p,W,hp,rfl⟩ := VolumePaper.Design.designValues_nonempty r
  exact (le_iInf (fun f : Fin l → Fin m => EReal.coe_nonneg.mpr
    (((Matrix.PosDef.one.smul hs).add_posSemidef
      (Matrix.posSemidef_self_mul_conjTranspose ((W.submatrix f id)*B))).inv.posSemidef.trace_nonneg))).trans
    (le_sSup ⟨m,p,W,Set.mem_univ _,hp,rfl⟩)

/-- One-sided unrestricted bound by the exact infimum over all physical
inverse flat trial limits, including rank zero and all positive dust masses. -/
theorem unrestricted_inverse_upper {l : ℕ} (hl : 0<l) (c : ℝ)
    (hc : inverseInfimum l Set.univ<c) : ∀ᶠ n : ℕ in atTop,C n (n-l)<c := by
  have ne : (inverseTrialValues l Set.univ).Nonempty :=
    ⟨inverseTrialAt (fun _ : Fin 0 => 1) 1 l,0,fun _ => 1,1,Set.mem_univ _,fun _ => one_pos,one_pos,rfl⟩
  obtain ⟨_,⟨r,a,s,_,ha,hs,rfl⟩,lt⟩ := exists_lt_of_csInf_lt ne hc
  have t := (inverse_positive_flat_trial hl a ha s hs).2 (c-inverseTrialAt a s l) (sub_pos.mpr lt)
  apply t.mono
  intro n hn
  change C n (n-l) < inverseTrialAt a s l+(c-inverseTrialAt a s l) at hn
  linarith only [hn]

#print axioms unrestricted_inverse_upper

end
end VolumePaper.FixedEnd
