import VolumePaper.FixedEndDirectInfimum
import VolumePaper.UniversalPadding

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design
open scoped BigOperators Classical
noncomputable section

theorem direct_reindex {r k : ℕ} (D : Square r) (σ : Equiv.Perm (Fin r)) :
    extendedDesign k (D.submatrix σ σ)=extendedDesign k D := by
  have forward (A : Square r) (e : Equiv.Perm (Fin r)) :
      extendedDesign k A≤extendedDesign k (A.submatrix e e) := by
    apply sSup_le
    rintro z ⟨m,p,W,iso,rfl⟩
    let V := W.submatrix id e
    have vi : Isotropic p V := by
      refine ⟨iso.positive,iso.mass,?_⟩
      ext i j
      have h := congrArg (fun M : Square r => M (e i) (e j)) iso.moment
      simpa only [Matrix.sum_apply,Matrix.smul_apply,vecMulVec_apply,submatrix_apply,V,id_eq,Matrix.one_apply,e.injective.eq_iff]
        using h
    apply le_sSup
    refine ⟨m,p,V,vi,?_⟩
    apply iInf_congr
    intro f
    let X := W.submatrix f id
    let Y := V.submatrix f id
    let M := A+Xᵀ*X
    let N := A.submatrix e e+Yᵀ*Y
    have eq : N=M.submatrix e e := by ext i j; rfl
    change (if M.PosDef then (M⁻¹.trace:EReal) else ⊤)=(if N.PosDef then (N⁻¹.trace:EReal) else ⊤)
    have pd : N.PosDef↔M.PosDef := by
      rw [eq]
      constructor
      · intro h
        have z := h.submatrix e.symm.injective
        simpa [submatrix_submatrix,Function.comp_def] using z
      · exact fun h => h.submatrix e.injective
    by_cases h : M.PosDef
    · rw [if_pos h,if_pos (pd.mpr h),eq,inv_submatrix_equiv]
      exact congrArg (fun x : ℝ => (x:EReal)) (Equiv.sum_comp e (fun j => M⁻¹ j j)).symm
    · rw [if_neg h,if_neg (fun p => h (pd.mp p))]
  refine le_antisymm ?_ (forward D σ)
  simpa [submatrix_submatrix,Function.comp_def] using forward (D.submatrix σ σ) σ.symm

theorem directTrial_reindex {r : ℕ} (a : Fin r→ℝ) (e : Equiv.Perm (Fin r)) (k : ℕ) :
    directTrial (a ∘ e) k=directTrial a k := by
  have diag : diagonal (fun j => ((a ∘ e) j)⁻¹)=(diagonal (fun j => (a j)⁻¹)).submatrix e e := by
    ext i j; by_cases z : i=j <;> simp [diagonal_apply,z,e.injective.eq_iff]
  simp only [directTrial,diag,direct_reindex,trialCoefficient,universal_elementary_permute]

theorem zero_rank_design (k : ℕ) (D : Square 0) : extendedDesign k D=0 := by
  refine le_antisymm ?_ (extended_design_nonneg D)
  apply sSup_le
  rintro z ⟨m,p,W,iso,rfl⟩
  have ht : 0<m := by
    by_contra! h
    have e : m=0 := by omega
    subst m
    simpa using iso.mass
  let f : Fin k→Fin m := fun _ => ⟨0,ht⟩
  refine (iInf_le _ f).trans ?_
  let M := D+(W.submatrix f id)ᵀ*W.submatrix f id
  change (if M.PosDef then (M⁻¹.trace:EReal) else ⊤)≤_
  rw [show M=1 from Subsingleton.elim _ _,if_pos (Matrix.PosDef.one (R:=ℝ)),inv_one,trace_one]
  norm_num

theorem zero_rank_trial (a : Fin 0→ℝ) (s : ℝ) (hs : 0<s) (k : ℕ) : directTrialAt a s k=1 := by
  have div (j : ℕ) : trialCoefficientAt a s j=s^j/(j.factorial:ℝ) := by
    unfold trialCoefficientAt
    rw [show (range (0+1)).filter (fun i => i≤j)={0} by ext i; simp; omega,sum_singleton]
    simp [elementary]
  rw [directTrialAt,zero_rank_design,div,div,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  simp only [EReal.toReal_zero,add_zero,mul_one]
  field_simp

/-- All finite ranks, all positive head vectors in their original order,
and all positive dust masses give precisely the normalized ordered trial
values, including the zero-head trial as an actual game. -/
theorem unrestricted_direct_trial_values (k : ℕ) :
    directTrialValues k Set.univ=
      {z | ∃ (r : ℕ) (a : Fin r→ℝ) (s : ℝ),(∀ j,0<a j) ∧ 0<s ∧ z=directTrialAt a s k} := by
  ext z
  constructor
  · rintro (rfl|⟨r,a,_,_,ha,_,rfl⟩)
    · exact ⟨0,fun _ => 1,1,fun _ => zero_lt_one,zero_lt_one,(zero_rank_trial _ _ zero_lt_one _).symm⟩
    · exact ⟨r,a,1,ha,zero_lt_one,by simp [direct_trial_scale a ha 1 zero_lt_one k]⟩
  · rintro ⟨r,a,s,ha,sp,rfl⟩
    by_cases hr : r=0
    · subst r; exact Or.inl (zero_rank_trial a s sp k)
    let b i := a i/s
    let e := Tuple.sort (fun i => -b i)
    have ord : Antitone (b ∘ e) := fun _ _ hij => neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -b i) hij)
    exact Or.inr ⟨r,b ∘ e,Set.mem_univ _,Nat.pos_of_ne_zero hr,fun j => div_pos (ha _) sp,ord,
      (direct_trial_scale a ha s sp k).trans (directTrial_reindex b e k).symm⟩

end
end VolumePaper.FixedEnd
