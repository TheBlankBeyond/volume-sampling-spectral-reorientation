import VolumePaper.MultiEndDirectAddress
import VolumePaper.MultiEndDirectWeightedRows

namespace VolumePaper.MultiEnd
open Matrix Finset Real VolumePaper.Model
open scoped BigOperators
noncomputable section

def directCoreAxes {N d : ℕ} : (Fin N⊕Fin (N*d))≃DirectCells d N where
  toFun := Sum.elim (fun i=>(0,i)) (fun k=>((finProdFinEquiv.symm k).2.succ,(finProdFinEquiv.symm k).1))
  invFun := fun (j,i)=>Fin.cases (.inl i) (fun t=>.inr (finProdFinEquiv (i,t))) j
  left_inv := by
    rintro (i|k)
    · rfl
    · obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
      simp only [Sum.elim_inr,Equiv.symm_apply_apply,Fin.cases_succ]
  right_inv := by
    rintro ⟨j,i⟩;refine Fin.cases ?_ (fun t=>?_) j
    · rfl
    · simp only [Fin.cases_succ,Sum.elim_inr,Equiv.symm_apply_apply]

def directContrastWeight {N d : ℕ} (w : Fin d→Fin N→ℝ) (k : Fin (N*d)) :=
  w (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1

def directContrastRows {N d : ℕ} (P : Square (d+1)) (Q : Fin d→Square N)
    (w : Fin d→Fin N→ℝ) (g : Fin N) (a : Fin (d+1)) (k : Fin (N*d)) :=
  let z : Fin N × Fin d := finProdFinEquiv.symm k
  (P a z.2.succ*Q z.2 g z.1)*sqrt (((d+1:ℕ):ℝ)*directContrastWeight w k)

theorem direct_contrast_floor {N d : ℕ} (np : 0<N) (P : Square (d+1)) (Q : Fin d→Square N)
    (w : Fin d→Fin N→ℝ) (wp : ∀j i,0≤w j i) (diag : ∀j i,(∑t,w j t*(Q j i t)^2)=(∑t,w j t)/N)
    (unit : ∀a,(d+1:ℕ)*(∑j : Fin d,(P a j.succ)^2)=(d:ℝ)) {lo width : ℝ}
    (lb : ∀j,lo≤∑t,w j t) (ub : ∀j,(∑t,w j t)≤lo+width) (g : Fin N) (a : Fin (d+1)) :
    (∑j,∑t,w j t)-(d:ℝ)*width≤N*∑k,(directContrastRows P Q w g a k)^2 := by
  have norm : (∑k,(directContrastRows P Q w g a k)^2)=((d+1:ℕ):ℝ)*∑j : Fin d,∑t,w j t*(P a j.succ*Q j g t)^2 := by
    rw [←finProdFinEquiv.sum_comp (fun k=>(directContrastRows P Q w g a k)^2),Fintype.sum_prod_type,sum_comm,mul_sum]
    apply sum_congr rfl;intro j _
    rw [mul_sum];apply sum_congr rfl;intro i _
    simp only [directContrastRows,directContrastWeight,Equiv.symm_apply_apply,mul_pow,
      sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (wp j i))]
    ring
  rw [norm];exact (direct_subtype_variance np P Q w diag unit a g lb ub).1

theorem direct_contrast_caps {N d p : ℕ} (labels : DirectCells d N≃Fin p)
    (P : Square (d+1)) (Q : Fin d→Square N) (po : Orthogonal P) (qo : ∀j,Orthogonal (Q j))
    (w : Fin d→Fin N→ℝ) (wn : ∀j i,0≤w j i) {K : ℝ} (kp : 0≤K) (cap : ∀j i,w j i≤K)
    (p₀ : DirectAddress (d+1) N) :
    let X := p₀.singleRows (directContrastRows P Q w)
    let H := ((d+1:ℕ):ℝ)*K
    (H • (1 : Square p₀.J.card)-X*Xᵀ).PosSemidef ∧ (H • (1 : Square (N*d))-Xᵀ*X).PosSemidef := by
  let Q' : Fin (d+1)→Square N := Fin.cons (1 : Square N) Q
  have qo' : ∀j,Orthogonal (Q' j) := Fin.cases (by simp [Orthogonal,Parseval,Q']) qo
  let B := (directSubtypeBasis P Q').submatrix labels.symm labels.symm
  have bo : Orthogonal B := by
    unfold Orthogonal Parseval B
    rw [transpose_submatrix,submatrix_mul_equiv,direct_subtype_basis_orthogonal P Q' po qo',submatrix_one_equiv]
  let f : Fin p₀.J.card ↪ Fin p := ⟨fun i=>labels (p₀.tag (p₀.rowMap i),p₀.rowMap i),by
    intro i j eq;exact p₀.rowMap.injective (congrArg Prod.snd (labels.injective eq))⟩
  let β := directCoreAxes.trans labels
  let t := fun k=>((d+1:ℕ):ℝ)*directContrastWeight w k
  have ret := direct_complement_weights β B bo f t (fun i=>mul_nonneg (Nat.cast_nonneg _) (wn _ _))
    (mul_nonneg (Nat.cast_nonneg _) kp) (fun i=>mul_le_mul_of_nonneg_left (cap _ _) (Nat.cast_nonneg _))
  have eq : B.submatrix f (fun j=>β (.inr j))*diagonal (fun i=>sqrt (t i))=p₀.singleRows (directContrastRows P Q w) := by
    ext i j
    simp [Matrix.mul_diagonal,DirectAddress.singleRows,B,β,f,directCoreAxes,directContrastRows,
      direct_subtype_basis_entry,Q',t]
  dsimp only at ret ⊢
  rw [eq] at ret
  exact ret

end
end VolumePaper.MultiEnd

