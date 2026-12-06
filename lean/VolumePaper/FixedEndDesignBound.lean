import VolumePaper.FixedEndFeasibleDesign
import VolumePaper.FixedEndThinning

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators Classical

/-- Boundedness of the actual finite isotropic-law game on all its
permitted diagonal prior faces. The bound is uniform in the support
population, and singular words retain infinite cost. -/
theorem extended_design_finite {r k : ℕ} (hr : 0<r)
    (a : Fin r → ℝ) (ha : ∀ j,0≤a j) (hk : (univ.filter (fun j => a j=0)).card≤k) :
    ∃ C : ℝ, extendedDesign k (diagonal a) ≤ (C:EReal) := by
  let N := (r+1).choose 2
  have hn : 0<N := Nat.choose_pos (by omega)
  have hD : (diagonal a).PosSemidef := posSemidef_diagonal_iff.mpr ha
  obtain ⟨C,hC⟩ := uniform_regularized_frame_words (m:=N) (k:=k) (diagonal a) hD
    (fun W hW => feasible_kernel_word hn a ha hk W hW)
  refine ⟨C, sSup_le ?_⟩
  rintro _ ⟨m,p,W,hp,rfl⟩
  have mpos : 0<m := by
    by_contra! hm
    have me : m=0 := by omega
    subst m
    simpa using hp.mass
  have iso (i j : Fin r) : ∑ b,p b*(W b i*W b j) = if i=j then 1 else 0 := by
    have h := congrArg (fun M : Square r => M i j) hp.moment
    simpa only [Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul,Matrix.one_apply]
      using h
  obtain ⟨t,ht,exactMoment,_,_,size⟩ :=
    (thin_isotropic_law hr W p (fun i => (hp.positive i).le) hp.mass iso).1
  let S := univ.filter (fun i => 0<t i)
  let h := S.card
  let e : Fin h ≃ S := Fintype.equivOfCardEq (by simp [h])
  let en : Fin h ↪ Fin N := Fin.castLEEmb size
  let ix (i : Fin N) : Fin m :=
    if hi : i.val<h then (e ⟨i.val,hi⟩).val else ⟨0,mpos⟩
  let weight (i : Fin N) : ℝ := if i.val<h then t (ix i) else 0
  let U : RMat N r := fun i j => Real.sqrt (weight i)*W (ix i) j
  have weightNonneg i : 0≤weight i := by
    unfold weight
    split_ifs
    · exact ht.1 (ix i)
    · exact le_rfl
  have weightAtMost i : weight i≤1 := by
    unfold weight
    split_ifs
    · exact ht.2 (ix i)
    · exact zero_le_one
  have wsum (i j : Fin r) :
      ∑ b : Fin N, weight b*(W (ix b) i*W (ix b) j) =
        ∑ b : Fin m,t b*(W b i*W b j) := by
    let q (b : Fin N) := weight b*(W (ix b) i*W (ix b) j)
    let s (b : Fin m) := t b*(W b i*W b j)
    have zeroOff (b : Fin N) (hb : b ∉ univ.map en) : ¬b.val<h :=
      fun hl => hb (mem_map.mpr ⟨⟨b.val,hl⟩,mem_univ _,Fin.ext rfl⟩)
    change ∑ b,q b=∑ b,s b
    calc
      _ = ∑ b ∈ univ.map en,q b := (sum_subset (subset_univ _) (fun b _ hb => by
        simp [q,weight,zeroOff b hb])).symm
      _ = ∑ b : Fin h,s (e b).val := by
        rw [sum_map]
        apply sum_congr rfl
        intro b _
        have hb : (en b).val<h := b.isLt
        simp [q,s,weight,ix,hb,en]
      _ = ∑ b : S,s b.val := e.sum_comp (fun b : S => s b.val)
      _ = ∑ b ∈ S,s b := (sum_subtype S (by simp) s).symm
      _ = _ := sum_subset (subset_univ _) (fun b _ hb => by
        have H : ¬0<t b := by simpa [S] using hb
        have eq : t b=0 := le_antisymm (le_of_not_gt H) (ht.1 b)
        simp [s,eq])
  have hU : Parseval U := by
    ext i j
    change (∑ b,U b i*U b j) = _
    rw [Matrix.one_apply,←exactMoment]
    rw [←wsum]
    apply sum_congr rfl
    intro b _
    calc
      _ = (Real.sqrt (weight b))^2 * (W (ix b) i*W (ix b) j) := by dsimp [U]; ring
      _ = _ := by rw [Real.sq_sqrt (weightNonneg b)]
  obtain ⟨f,hM,hloss⟩ := hC U hU
  let X := W.submatrix (ix ∘ f) id
  let Y := U.submatrix f id
  let B := diagonal a+Yᵀ*Y
  let M := diagonal a+Xᵀ*X
  have le : (M-B).PosSemidef := by
    have eq : M-B=∑ j : Fin k,(1-weight (f j)) • vecMulVec (X j) (X j) := by
      ext i l
      simp only [M,B,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,transpose_apply,
        Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]
      rw [add_sub_add_left_eq_sub,←sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      have mul : Y j i*Y j l=weight (f j)*(X j i*X j l) := by
        change (Real.sqrt _*W _ _)*(Real.sqrt _*W _ _) = _
        calc
          _ = (Real.sqrt (weight (f j)))^2 * (X j i*X j l) := by
            simp [X]; ring
          _ = _ := by rw [Real.sq_sqrt (weightNonneg (f j))]
      rw [mul]
      ring
    rw [eq]
    exact Matrix.posSemidef_sum univ (fun j _ =>
      (rankOne_posSemidef (X j)).smul (sub_nonneg.mpr (weightAtMost (f j))))
  have hB' : B.PosDef := hM
  have hpM : M.PosDef := by
    have eq : B+(M-B)=M := by abel
    rw [←eq]
    exact hB'.add_posSemidef le
  have hl : M⁻¹.trace≤C := (VolumePaper.PairEnd.trace_inv_antitone M B hpM hM le).trans hloss.le
  refine (iInf_le _ (ix ∘ f)).trans ?_
  change (if M.PosDef then (M⁻¹.trace:EReal) else ⊤) ≤ (C:EReal)
  rw [if_pos hpM,EReal.coe_le_coe_iff]
  exact hl

#print axioms extended_design_finite
end VolumePaper.FixedEnd
