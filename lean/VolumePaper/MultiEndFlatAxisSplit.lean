import VolumePaper.MultiEndAnisotropicGameBudget

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- Split the group-constant covariance at the true strong eigenvalues.
The bridge modes obey their weak spectral bound on all distinct labels. -/
theorem flat_axis_split {N r s : ℕ} (base : (Fin r⊕Fin s)≃Fin N)
    (v : Fin N→ℝ) (vp : ∀i,0≤v i) (W : Square N) (ort : Orthogonal W)
    (U : RMat N r) (frame : ∀i j,W i (base (.inl j))=U i j)
    {c : ℝ} (cn : 0≤c) (weak : ∀i,v (base (.inr i))≤c) :
    ∃B : Square N,B.PosSemidef ∧ (c • (1 : Square N)-B).PosSemidef ∧
      orientation v W=U*diagonal (fun i=>v (base (.inl i)))*Uᵀ+B := by
  classical
  let b (i : Fin N) := Sum.elim (fun _ : Fin r=>0) (fun j=>v (base (.inr j))) (base.symm i)
  have left (i : Fin r) : b (base (.inl i))=0 := by simp [b]
  have right (i : Fin s) : b (base (.inr i))=v (base (.inr i)) := by simp [b]
  have bnd (i : Fin N) : 0≤b i ∧ b i≤c := by
    obtain ⟨i,rfl⟩ := base.surjective i
    cases i with
    | inl j => rw [left]; exact ⟨le_rfl,cn⟩
    | inr j => rw [right]; exact ⟨vp _,weak _⟩
  let B := orientation b W
  have op (u : Fin N→ℝ) (pos : ∀i,0≤u i) : (orientation u W).PosSemidef :=
    (posSemidef_diagonal_iff.mpr pos).mul_mul_conjTranspose_same W
  have gap := op (fun i=>c-b i) (fun i=>sub_nonneg.mpr (bnd i).2)
  have diag : diagonal (fun i=>c-b i)=c • (1 : Square N)-diagonal b := by
    ext i j; by_cases eq : i=j <;> simp [eq,diagonal_apply,one_apply]
  refine ⟨B,op _ (fun i=>(bnd i).1),?_,?_⟩
  · simpa only [B,orientation,diag,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,show W*Wᵀ=1 from mul_eq_one_comm.mp ort] using gap
  · ext i j
    rw [Matrix.add_apply,show B=orientation b W from rfl,pairtail_orient_entry,pairtail_orient_entry]
    rw [←base.sum_comp (fun g=>W i g*v g*W j g),←base.sum_comp (fun g=>W i g*b g*W j g)]
    simp only [Fintype.sum_sum_type,left,right,frame,mul_zero,zero_mul,sum_const_zero,zero_add]
    congr 1
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply]

/-- Increasing the strong inverse axes to clipped prices preserves Loewner order. -/
theorem clipped_signal_gap {N r : ℕ} (X : RMat N r) (w v : Fin r→ℝ)
    (wp : ∀i,0<w i) (less : ∀i,w i≤v i) :
    let T := diagonal (fun i=>(sqrt (w i))⁻¹)
    ((X*T)*(X*T)ᵀ-X*diagonal (fun i=>(v i)⁻¹)*Xᵀ).PosSemidef := by
  let T := diagonal (fun i=>(sqrt (w i))⁻¹)
  have eq : T*Tᵀ=diagonal (fun i=>(w i)⁻¹) := by
    rw [show T=diagonal _ from rfl,diagonal_transpose,diagonal_mul_diagonal]
    congr 1; funext i
    rw [←_root_.mul_inv_rev,←sq,sq_sqrt (wp i).le]
  have d : (diagonal (fun i=>(w i)⁻¹)-diagonal (fun i=>(v i)⁻¹)).PosSemidef := by
    rw [diagonal_sub]
    exact posSemidef_diagonal_iff.mpr (fun i=>sub_nonneg.mpr (inv_anti₀ (wp i) (less i)))
  have h := d.mul_mul_conjTranspose_same X
  change ((X*T)*(X*T)ᵀ-X*diagonal (fun i=>(v i)⁻¹)*Xᵀ).PosSemidef
  rw [transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc T Tᵀ,eq]
  simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc,conjTranspose_eq_transpose_of_trivial] using h

#print axioms flat_axis_split
#print axioms clipped_signal_gap
end VolumePaper.MultiEnd
