import VolumePaper.GrowingHeadBarrierUpdate
import VolumePaper.GrowingHeadLowerShift
import VolumePaper.GrowingHeadShift

namespace VolumePaper.ExpansionSpectralMean
open Finset Matrix VolumePaper.Model
noncomputable section

/-- One joint step in the head and tail gaps, before translating their
locations back into weighted second-moment matrices. -/
theorem growing_head_common_step {n k m : ℕ} (hk : 0<k) (hm : 0<m)
    (u : RMat n k) (v : RMat n m) (P : Square m) (hP : P.PosDef)
    (parseval : ∑ i,vecMulVec (u i) (u i)=1)
    (cov : ∑ i,vecMulVec (v i) (v i)=P)
    (C : Square k) (F : Square m) (hC : C.PosDef) (hF : F.PosDef)
    {s e A δ : ℝ} (hs : C⁻¹.trace≤s) (hs1 : s<1)
    (he : (P*F⁻¹).trace≤e) (hδ : 0<δ) (cap : (A • (1 : Square m)-P).PosSemidef)
    (compare : A/δ+e≤1-s) :
    ∃ (i : Fin n) (t : ℝ), 0<t ∧
      let C' := C-1+t • vecMulVec (u i) (u i)
      let F' := F+δ • (1 : Square m)-t • vecMulVec (v i) (v i)
      C'.PosDef ∧ F'.PosDef ∧ C'⁻¹.trace≤s ∧ (P*F'⁻¹).trace≤e := by
  let D := C-1
  let R := F+δ • (1 : Square m)
  let dh := D⁻¹.trace-C⁻¹.trace
  let dt := (P*F⁻¹).trace-(P*R⁻¹).trace
  obtain ⟨hD,dhp,scores⟩ := head_lower_shift hk C hC s hs hs1
  have hR : R.PosDef := hF.add_posSemidef (Matrix.PosDef.one.posSemidef.smul hδ.le)
  have sym : (R⁻¹)ᵀ=R⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hR.inv.isHermitian.eq
  have dsym : (D⁻¹)ᵀ=D⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hD.inv.isHermitian.eq
  have nonzero : ∃ i, v i≠0 := by
    by_contra! z
    have e : P=0 := by rw [←cov]; simp [z]
    letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    have h := hP.det_pos
    rw [e,det_zero (Fin.pos_iff_nonempty.mp hm)] at h
    exact (lt_irrefl 0) h
  have Runit : IsUnit (R⁻¹).det := isUnit_iff_ne_zero.mpr hR.inv.det_pos.ne'
  have posv : ∃ i, 0<(v i ⬝ᵥ (R⁻¹*ᵥ v i)) := by
    obtain ⟨i,hi⟩ := nonzero
    exact ⟨i,by simpa only [star_trivial] using hR.inv.dotProduct_mulVec_pos hi⟩
  have ps : 0<(R⁻¹*R⁻¹*P).trace := by
    have e : (R⁻¹*R⁻¹*P).trace=∑ i : Fin n, (R⁻¹*ᵥ v i) ⬝ᵥ (R⁻¹*ᵥ v i) := by
      let z : RMat n m := fun i => R⁻¹*ᵥ v i
      have hz := quadratic_score_trace z (1 : Square m)
      simp only [z,one_mulVec,Matrix.one_mul,transformed_score_covariance,cov,sym] at hz
      rw [hz]
      exact (trace_mul_cycle R⁻¹ P R⁻¹).symm
    rw [e]
    obtain ⟨i,hi⟩ := nonzero
    have mult : R⁻¹*ᵥ v i≠0 := by
      intro h
      have invert : R*ᵥ (R⁻¹*ᵥ v i)=v i := by
        rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hR.det_pos.ne'),one_mulVec]
      rw [h,mulVec_zero] at invert
      exact hi invert.symm
    exact sum_pos' (fun j _ => by simpa only [star_trivial] using dotProduct_self_star_nonneg (R⁻¹*ᵥ v j))
      ⟨i,mem_univ _,by simpa only [star_trivial] using dotProduct_self_star_pos_iff.mpr mult⟩
  have weighted := upper_shift_weighted_trace v P F cov hF hδ.le
  change δ*(R⁻¹*R⁻¹*P).trace≤(F⁻¹*P).trace-(R⁻¹*P).trace at weighted
  rw [trace_mul_comm (F⁻¹) P,trace_mul_comm (R⁻¹) P] at weighted
  change δ*(R⁻¹*R⁻¹*P).trace≤dt at weighted
  have dtp : 0<dt := (mul_pos hδ ps).trans_le weighted
  let low i := ((D⁻¹*ᵥ u i) ⬝ᵥ (D⁻¹*ᵥ u i))/dh-(u i ⬝ᵥ (D⁻¹*ᵥ u i))
  let high i := (v i ⬝ᵥ (R⁻¹*ᵥ v i))+((R⁻¹*ᵥ v i) ⬝ᵥ (P*ᵥ (R⁻¹*ᵥ v i)))/dt
  have hlow : 1-s≤∑ i,low i := by
    change 1-s≤∑ i : Fin n,(((D⁻¹*ᵥ u i) ⬝ᵥ (D⁻¹*ᵥ u i))/dh-(u i ⬝ᵥ (D⁻¹*ᵥ u i)))
    rw [head_lower_score_sum u D⁻¹ parseval dsym dh]
    exact scores
  have hhn (i) : 0≤high i := by
    exact add_nonneg (by simpa only [star_trivial] using hR.inv.posSemidef.dotProduct_mulVec_nonneg (v i))
      (div_nonneg (by simpa only [star_trivial] using
        hP.posSemidef.dotProduct_mulVec_nonneg (R⁻¹*ᵥ v i)) dtp.le)
  have hhp : 0<∑ i,high i := by
    obtain ⟨i,hi⟩ := posv
    have rhs : 0≤((R⁻¹*ᵥ v i) ⬝ᵥ (P*ᵥ (R⁻¹*ᵥ v i)))/dt :=
      div_nonneg (by simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (R⁻¹*ᵥ v i)) dtp.le
    exact sum_pos' (fun j _ => hhn j) ⟨i,mem_univ _,add_pos_of_pos_of_nonneg hi rhs⟩
  have hA : 0≤A := by
    let j : Fin m := ⟨0,hm⟩
    have b := cap.diag_nonneg (i:=j)
    have p : 0≤P j j := hP.posSemidef.diag_nonneg
    simp [Matrix.one_apply] at b
    linarith only [b,p]
  have hhigh : ∑ i,high i≤A/δ+e := by
    have h := weighted_upper_score_sum v P R⁻¹ cov sym A cap dt dtp
    have ratio : A*(R⁻¹*R⁻¹*P).trace/dt≤A/δ := by
      rw [div_le_div_iff₀ dtp hδ]
      nlinarith only [mul_le_mul_of_nonneg_left weighted hA]
    have t : (R⁻¹*P).trace≤e := by
      rw [trace_mul_comm]
      dsimp only [dt] at dtp
      linarith only [dtp,he]
    exact h.trans (by linarith only [ratio,t])
  obtain ⟨i,p,win⟩ := joint_score_step low high hhn hhp (hhigh.trans (compare.trans hlow))
  refine ⟨i,(low i)⁻¹,inv_pos.mpr p,?_⟩
  have step := joint_barrier_matrix_update D R P hD hR hP (u i) (v i) p dhp dtp (le_refl _) win
  exact ⟨step.1,step.2.1,step.2.2.1.trans (by
    change D⁻¹.trace-(D⁻¹.trace-C⁻¹.trace)≤s
    linarith only [hs]), step.2.2.2.trans (by
    change (P*R⁻¹).trace+((P*F⁻¹).trace-(P*R⁻¹).trace)≤e
    linarith only [he])⟩

#print axioms growing_head_common_step

end
end VolumePaper.ExpansionSpectralMean
