import VolumePaper.FixedEndTransfer
import VolumePaper.FixedEndPatternLimit
import VolumePaper.PlanarSpikeEnd
import VolumePaper.SpikeEndTwo
import VolumePaper.DesignFidelity
import VolumePaper.FixedBetaTwo
import VolumePaper.MultiEndDesignPad

namespace VolumePaper.FixedEnd
open Matrix Finset Filter VolumePaper.Model VolumePaper.Design
open scoped BigOperators Topology Classical
noncomputable section

private theorem lower_of_counts {m k : ℕ} (W : RMat m 2) (p : Fin m → ℝ) (hp : Isotropic p W)
    (C : ℝ) (h : ∀ h : Fin m → ℕ, (∑ j,h j)=k →
      let Q := ∑ j,(h j:ℝ) • vecMulVec (W j) (W j)
      0<Q.det → C≤Q⁻¹.trace) : (C:EReal)≤extendedDesign k (0:Square 2) := by
  let cost (f : Fin k → Fin m) : EReal := let X := W.submatrix f id
    if (Xᵀ*X).PosDef then ((Xᵀ*X)⁻¹.trace:EReal) else ⊤
  have hs : (⨅ f,cost f)≤extendedDesign k (0:Square 2) := by
    apply le_sSup
    refine ⟨m,p,W,hp,?_⟩
    simp only [cost,zero_add]
  apply le_trans _ hs
  apply le_iInf
  intro f
  let X := W.submatrix f id
  have cnt : (∑ j, wordCount f j)=k := by
    have eq := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k)))
      (t := (univ : Finset (Fin m))) (f := f) (fun i _ => mem_univ (f i))
    simpa [wordCount] using eq.symm
  have info : (∑ j,(wordCount f j:ℝ) • vecMulVec (W j) (W j))=Xᵀ*X := by
    rw [moment_gram,show X=W.submatrix f id from rfl,word_count_gram]
  by_cases hpd : (Xᵀ*X).PosDef
  · have hh := h (wordCount f) cnt
    dsimp only at hh
    rw [info] at hh
    simpa only [cost,show W.submatrix f id=X from rfl,if_pos hpd,EReal.coe_le_coe_iff]
      using hh hpd.det_pos
  · change _ ≤ (if (Xᵀ*X).PosDef then _ else ⊤)
    rw [if_neg hpd]
    exact le_top

/-- The actual planar finite-law supremum has the manuscript's sharp lower
bound, using all ordered k-words and assigning singular words positive infinity. -/
theorem planar_design_lower {k : ℕ} (hk : 2≤k) :
    ((2*(k:ℝ)/((k:ℝ)^2-1):ℝ):EReal)≤extendedDesign k (0:Square 2) := by
  let m := k/2
  have hm : 0<m := by dsimp [m]; omega
  by_cases he : k%2=0
  · have eq : k=2*m := by dsimp [m]; omega
    obtain ⟨p,W,pp,pm,pi,hl,_⟩ := PlanarSpikeEnd.even_planar_lower hm
    rw [eq]
    apply lower_of_counts W p ⟨pp,pm,pi⟩
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using hl
  · have eq : k=2*m+1 := by dsimp [m]; omega
    obtain ⟨p,W,pp,pm,pi,hl,_⟩ := PlanarSpikeEnd.odd_planar_lower hm
    rw [eq]
    apply lower_of_counts W p ⟨pp,pm,pi⟩
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using hl

/-- The upper bound at selection count two follows independently from the
previously checked saturated planar support game. -/
theorem planar_two_design_exact : extendedDesign 2 (0:Square 2)=(↑(4/3:ℝ):EReal) := by
  apply le_antisymm _ (by norm_num at *; convert planar_design_lower (k:=2) (by decide) using 1 <;> norm_num)
  apply sSup_le
  rintro z ⟨m,p,W,hp,rfl⟩
  have ne : ProjectorLimit.hasBasis W := MultiEnd.isotropic_has_basis hp
  obtain ⟨J,hJ,hn,hc⟩ := exists_min_basis W ne
  have hh : basisCost W∈designValues 2 := ⟨m,p,W,hp,rfl⟩
  have beta_bound : basisCost W≤4/3 := by
    rw [← beta_two]
    exact le_csSup (designValues_bddAbove 2) hh
  let e : Fin 2 ≃ J := (Fintype.equivFinOfCardEq (by simpa using hJ)).symm
  let f : Fin 2 → Fin m := fun i => (e i).val
  let X := W.submatrix f id
  have ge : X*Xᵀ=(gram W J).submatrix e e := by ext i j; rfl
  have hdet : X.det≠0 := by
    have H := congrArg Matrix.det ge
    rw [det_submatrix_equiv_self,det_mul,det_transpose] at H
    exact left_ne_zero_of_mul (H.trans_ne hn)
  have hps : (Xᵀ*X).PosDef := (Matrix.posSemidef_conjTranspose_mul_self X).posDef_iff_det_ne_zero.mpr
    (by change (Xᵀ*X).det≠0; rw [det_mul,det_transpose]; exact mul_ne_zero hdet hdet)
  refine (iInf_le _ f).trans ?_
  change (if (0+Xᵀ*X).PosDef then ((0+Xᵀ*X)⁻¹.trace:EReal) else ⊤)≤_
  rw [zero_add,if_pos hps,EReal.coe_le_coe_iff,covariance_inverse_trace_eq X,ge,inv_submatrix_equiv]
  rw [hc] at beta_bound
  exact (e.sum_comp (fun j => (gram W J)⁻¹ j j)).le.trans beta_bound

end
end VolumePaper.FixedEnd
