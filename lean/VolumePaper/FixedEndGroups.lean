import VolumePaper.FixedEndPosterior
import VolumePaper.DiffusePhysical
import VolumePaper.DesignRankOne

namespace VolumePaper.FixedEnd
open Finset Matrix VolumePaper.Model VolumePaper.PairTail VolumePaper.Diffuse
open scoped BigOperators
noncomputable section

/-- A single orientation of a group with a prescribed list of contrast
eigenvalues protects every nonempty principal block. In physical coordinates
the protected ray consists of entries of the group's signal column. -/
theorem protective_group_blocks {n : ℕ} (u : Fin n → ℝ) (hu : ∀ j, 0<u j)
    (hs : Antitone u) {A : ℝ} (hA : 0≤A) (hcap : ∀ j, u j≤A) :
    ∃ O : Square (n+1), Orthogonal O ∧ ∀ I : Finset (Fin (n+1)), I.Nonempty →
      let v := fun i : I => O i.val 0
      let ell := ((∑ i, u i)-((I.card:ℝ)-1)*A)/I.card
      (principal (orientation (Fin.cons 0 u) O) I - ell • vecMulVec v v).PosSemidef := by
  classical
  obtain ⟨O,hO,protect⟩ := protective_orientation n u hu hs
  refine ⟨O,hO,?_⟩
  intro I hI
  let ev : Fin (n+1) → ℝ := Fin.cons (0:ℝ) u
  let v := fun i : I => O i.val 0
  let ell := ((∑ i, u i)-((I.card:ℝ)-1)*A)/I.card
  let C := rows O I
  let Q := principal (orientation ev O) I
  have hnon : Q.PosSemidef := (show (orientation ev O).PosSemidef from
    (show (diagonal ev).PosSemidef from posSemidef_diagonal_iff.mpr
      (Fin.cases le_rfl (fun i => (hu i).le))).mul_mul_conjTranspose_same O).submatrix _
  change (Q-ell • vecMulVec v v).PosSemidef
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hnon.isHermitian.sub
    ((VolumePaper.Design.rankOne_posSemidef v).isHermitian.smul (show IsSelfAdjoint ell from rfl))) ?_
  intro z
  let w := fun i : Fin (n+1) => if h : i∈I then z ⟨i,h⟩ else 0
  have restrictSum (g : Fin (n+1) → ℝ) (hg : ∀ i ∉ I, g i=0) :
      ∑ i, g i = ∑ i : I, g i := by
    rw [sum_coe_sort,Finset.sum_subset (subset_univ I) (fun i _ hi => hg i hi)]
  have crd (a) : coord O w a = (Cᵀ*ᵥz) a := by
    unfold coord
    rw [restrictSum _ (by intro i hi; simp [w,hi])]
    apply sum_congr rfl
    intro i _
    simp [w,C,rows]
  have hn : count w≤(I.card:ℝ) := by
    unfold count
    rw [restrictSum _ (by intro i hi; simp [w,hi])]
    calc
      _ ≤ ∑ _ : I, (1:ℝ) := sum_le_sum (fun _ _ => by split <;> norm_num)
      _ = _ := by simp
  have hform : z ⬝ᵥ (Q *ᵥ z) = ∑ j, u j * (coord O w j.succ)^2 := by
    change z ⬝ᵥ (principal (orientation ev O) I *ᵥ z) = _
    rw [principal_as_factor,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec]
    change (z ᵥ* C) ⬝ᵥ (diagonal ev *ᵥ (Cᵀ *ᵥ z)) = _
    rw [← mulVec_transpose]
    unfold dotProduct
    rw [Fin.sum_univ_succ (n := n)]
    simp only [mulVec_diagonal,ev,Fin.cons_zero,Fin.cons_succ,zero_mul,mul_zero,zero_add,crd]
    apply sum_congr rfl
    intro j _
    ring
  have epos : 0 ≤ energy u O w A := add_nonneg (mul_nonneg hA (sq_nonneg _))
    (sum_nonneg (fun j _ => mul_nonneg (hu j).le (sq_nonneg _)))
  have H := (protect w A hA hcap).trans (mul_le_mul_of_nonneg_right hn epos)
  have hhead : v ⬝ᵥ z=coord O w 0 := (crd 0).symm
  have hk : 0 < (I.card:ℝ) := by exact_mod_cast card_pos.mpr hI
  have final : ell*(coord O w 0)^2 ≤ ∑ j, u j*(coord O w j.succ)^2 := by
    dsimp only [ell]
    rw [div_mul_eq_mul_div,div_le_iff₀ hk]
    unfold energy at H
    linarith only [H]
  change 0 ≤ z ⬝ᵥ ((Q-ell • vecMulVec v v)*ᵥ z)
  rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,sub_nonneg,hform,
    vecMulVec_mulVec,dotProduct_smul,dotProduct_comm z v,hhead]
  simpa only [smul_eq_mul,pow_two] using final

/-- The lower comparison survives arbitrary correlations caused by repeated
group labels. B maps measurements to head coordinates, and P repeats or
rescales the actual group signals. No invertibility of P is required. -/
theorem protected_repeated_posterior {ι κ γ : Type*}
    [Fintype ι] [Fintype κ] [Fintype γ] [DecidableEq ι] [DecidableEq γ]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (X : Matrix γ ι ℝ)
    (L : Matrix γ γ ℝ) (hL : L.PosDef)
    (P : Matrix κ γ ℝ) (G : Matrix κ κ ℝ) (hG : (G-P*L*Pᵀ).PosSemidef)
    (B : Matrix ι κ ℝ) :
    (A⁻¹+Xᵀ*L⁻¹*X)⁻¹.trace ≤ (posteriorError A G (P*X) B).trace := by
  obtain ⟨_,_,optimal⟩ := posterior_minimum A L X hA hL
  have h := (optimal (B*P)).trace_nonneg
  have n := (hG.mul_mul_conjTranspose_same B).trace_nonneg
  change 0 ≤ (B*(G-P*L*Pᵀ)*Bᵀ).trace at n
  simp only [Matrix.mul_sub,Matrix.sub_mul,trace_sub,Matrix.mul_assoc] at n
  rw [trace_sub] at h
  simp only [posteriorError,trace_add,transpose_mul,Matrix.mul_assoc] at h ⊢
  linarith only [h,n]

/-- The actual posterior head covariance is achieved by a finite coefficient
matrix even when the selected tail noise is singular. -/
theorem actual_head_posterior {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℝ) (hA : A.IsHermitian)
    (X : Matrix κ ι ℝ) (Q : Matrix κ κ ℝ) (hQ : Q.PosDef) :
    posteriorError A (Q-X*A*Xᵀ) X (A*Xᵀ*Q⁻¹) =
      A-A*(Xᵀ*Q⁻¹*X)*A := by
  let C := A*Xᵀ*Q⁻¹
  letI := hQ.isUnit.invertible
  have cn : C*Q=A*Xᵀ := by simp [C,Matrix.mul_assoc]
  have ct : Cᵀ=Q⁻¹*X*A := by
    simp only [C,transpose_mul,transpose_transpose,
      show Aᵀ=A from hA, show Q⁻¹ᵀ=Q⁻¹ from hQ.inv.isHermitian,Matrix.mul_assoc]
  change posteriorError A (Q-X*A*Xᵀ) X C = _
  have exp : posteriorError A (Q-X*A*Xᵀ) X C =
      A-C*X*A-A*Xᵀ*Cᵀ+C*Q*Cᵀ := by
    simp only [posteriorError,transpose_sub,transpose_one,transpose_mul,Matrix.mul_sub,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_one,Matrix.mul_assoc]
    abel
  rw [exp,cn,sub_add_cancel]
  simp only [C,Matrix.mul_assoc]

/-- The complete physical lower comparison for a specified grouped selected
block. It combines the multiplicity-preserving noise floor, posterior
minimization and the loss of at most k times the tail ceiling in projection.
The only construction hypothesis is the explicit PSD comparison on the
selected physical noise block. -/
theorem physical_group_lower {n : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (ev : Fin n → ℝ) (he : ∀ j, 0<ev j) (O : Square n) (hO : Orthogonal O)
    (H I : Finset (Fin n)) {b : ℝ} (hb : 0≤b) (hcap : ∀ j ∈ Hᶜ, ev j≤b)
    (P : Matrix I γ ℝ) (G : Matrix γ H ℝ) (L : Matrix γ γ ℝ) (hL : L.PosDef)
    (hX : (fun i : I => fun j : H => O i j) = P*G)
    (hprot : (principal (orientation ev O) I -
        (P*G)*diagonal (fun j : H => ev j)*(P*G)ᵀ-P*L*Pᵀ).PosSemidef) :
    (∑ j ∈ Hᶜ, ev j) - I.card*b +
      ((diagonal (fun j : H => ev j))⁻¹+Gᵀ*L⁻¹*G)⁻¹.trace ≤ residual (orientation ev O) I := by
  let Q := principal (orientation ev O) I
  let A := diagonal (fun j : H => ev j)
  let X : Matrix I H ℝ := fun i j => O i j
  let C := A*Xᵀ*Q⁻¹
  have hA : A.PosDef := posDef_diagonal_iff.mpr (fun j => he _)
  have hQ : Q.PosDef := (orientation_posDef ev he O hO).submatrix Subtype.val_injective
  let g := inverseInfluence ev O I
  have entry (j : H) : (Xᵀ*Q⁻¹*X) j j = g j.val := by
    rw [Matrix.mul_assoc,show g j.val=inverseInfluence ev O I j.val from rfl,inverseInfluence_dot]
    simp only [X,Q,Matrix.mul_apply,transpose_apply,dotProduct,Matrix.mulVec]
  have cost : (posteriorError A (Q-X*A*Xᵀ) X C).trace =
      (∑ j ∈ H, ev j)-(∑ j ∈ H, ev j*(ev j*g j)) := by
    rw [show C=A*Xᵀ*Q⁻¹ from rfl,actual_head_posterior A hA.isHermitian X Q hQ,trace_sub]
    rw [← Finset.sum_coe_sort H ev,← Finset.sum_coe_sort H (fun j => ev j*(ev j*g j))]
    simp only [A,Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,Matrix.diagonal_apply_eq,
      Matrix.mul_diagonal,entry]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  have protect := protected_repeated_posterior A hA G L hL P (Q-X*A*Xᵀ) (by
    rw [show X=P*G from hX]; exact hprot) C
  rw [← show X=P*G from hX,cost] at protect
  obtain ⟨hg,hcount,hres⟩ := physical_influences ev he O hO I
  have cap := sum_le_sum (s := Hᶜ) (fun j hj => mul_le_mul_of_nonneg_right (hcap j hj)
    (mul_nonneg (he j).le (hg j)))
  rw [← mul_sum] at cap
  have hsmall : ∑ j ∈ Hᶜ, ev j*g j ≤ I.card := by
    rw [← hcount]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => mul_nonneg (he j).le (hg j))
  have total := cap.trans (mul_le_mul_of_nonneg_left hsmall hb)
  rw [hres,← sum_add_sum_compl H ev,
    ← sum_add_sum_compl H (fun j => ev j*(ev j*inverseInfluence ev O I j))]
  change _ + ((A⁻¹+Gᵀ*L⁻¹*G)⁻¹).trace ≤
    ((∑ j ∈ H, ev j)+(∑ j ∈ Hᶜ, ev j)) -
    ((∑ j ∈ H, ev j*(ev j*g j))+(∑ j ∈ Hᶜ, ev j*(ev j*g j)))
  linarith only [protect,total]

end
end VolumePaper.FixedEnd
