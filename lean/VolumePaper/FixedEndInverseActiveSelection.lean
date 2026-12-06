import VolumePaper.FixedEndInverseActiveEntries
import VolumePaper.FixedEndInverseBinTemplate
import VolumePaper.FixedEndInverseDummy
import VolumePaper.FixedEndInverseTangent

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.Design VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

/-- Pass active-orbit entry control through the actual inverse of EVERY
principal submatrix, allowing any number of omissions to fall in reserve. -/
theorem inverse_active_selected_cost {n h d r k : ℕ} (hn : 0<n) (hh : 0<h)
    (e : (Σ _i : Fin h,Fin (d+1)) ≃ Fin n) (V : RMat h r) (a : Fin r → ℝ)
    (ha : ∀ j,0≤a j) (K D : Square n) (hp : K.PosDef)
    (s η C : ℝ) (hs : 0<s) (hη : 0≤η)
    (entries : ∀ i j x y,(n:ℝ)*K (e ⟨i,x⟩) (e ⟨j,y⟩)=
      (h:ℝ)*(V*diagonal a*Vᵀ) i j+D (e ⟨i,x⟩) (e ⟨j,y⟩))
    (diag : ∀ x,D x x≤s+η) (low : ∀ i x y,-η≤D (e ⟨i,x⟩) (e ⟨i,y⟩))
    (cross : ∀ i j,i≠j → ∀ x y,|D (e ⟨i,x⟩) (e ⟨j,y⟩)|≤η)
    (game : ∀ f : Fin k → Fin h,C≤ inverseRidge s (diagonal (fun j => Real.sqrt (a j)))
      ((Real.sqrt (h:ℝ) • V).submatrix f id)) :
    ∀ J : Finset (Fin n),J.card≤k →
      C-(k:ℝ)^2*η/s^2≤(principal K J)⁻¹.trace/(n:ℝ)+((k-J.card:ℕ):ℝ)/s := by
  intro J size
  let g := J.card
  let b := k-g
  let E : Fin g ≃ J := (Fintype.equivFinOfCardEq (by simp [g])).symm
  let A := principal K J
  let Q := (n:ℝ) • (A.submatrix E E)
  let f (t : Fin g) := (e.symm (E t).val).1
  let y (t : Fin g) := (e.symm (E t).val).2
  have label t : e ⟨f t,y t⟩=(E t).val := e.apply_symm_apply _
  let B := diagonal (fun j => Real.sqrt (a j))
  let X := (Real.sqrt (h:ℝ) • V).submatrix f id
  let G := (X*B)*(X*B)ᵀ
  have Bsq : B*Bᵀ=diagonal a := by
    rw [show Bᵀ=B from Matrix.diagonal_transpose _,diagonal_mul_diagonal]
    congr 1
    funext j
    exact Real.mul_self_sqrt (ha j)
  have shape (i j : Fin g) : G i j=(h:ℝ)*(V*diagonal a*Vᵀ) (f i) (f j) := by
    have eq : G=X*diagonal a*Xᵀ := by simp only [G,transpose_mul,Matrix.mul_assoc,←Bsq]
    rw [eq,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply,X,Matrix.submatrix_apply,Matrix.smul_apply,smul_eq_mul,id_eq]
    apply sum_congr rfl; intro l _
    have q := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) h)
    nlinarith only [congrArg (fun t : ℝ => t*(V (f i) l*a l*V (f j) l)) q]
  have ae (i j : Fin g) : Q i j-G i j=D (E i).val (E j).val := by
    change (n:ℝ)*K (E i).val (E j).val-G i j=_
    have x := entries (f i) (f j) (y i) (y j)
    rw [label,label] at x
    rw [shape,x]
    abel
  have pA : A.PosDef := hp.submatrix Subtype.val_injective
  have pn : 0<(n:ℝ) := by exact_mod_cast hn
  have pp : Q.PosDef := (pA.submatrix E.injective).smul pn
  have tangent := inverse_tangent_repeated_noise f G Q (Matrix.posSemidef_self_mul_conjTranspose _) pp s η hs hη
    (fun i j eq l => by rw [shape,shape,eq])
    (fun i => by rw [ae]; linarith only [diag (E i).val])
    (fun i j _ eq => by
      rw [ae,←label i,←label j,←eq]
      exact low _ _ _)
    (fun i j neq => by rw [ae,←label i,←label j]; exact cross _ _ neq _ _)
  have traceQ : Q⁻¹.trace=A⁻¹.trace/(n:ℝ) := by
    rw [show Q=(n:ℝ) • A.submatrix E E from rfl,inv_smul_real _ pn.ne' (pA.submatrix E.injective).det_pos.ne',
      inv_submatrix_equiv,trace_smul,smul_eq_mul,div_eq_inv_mul]
    exact congrArg (fun t : ℝ => (n:ℝ)⁻¹*t) (Equiv.sum_comp E (fun i : J => A⁻¹ i i))
  rw [traceQ] at tangent
  change inverseRidge s B X-(g:ℝ)^2*η/s^2≤_ at tangent
  have eqsize : g+b=k := Nat.add_sub_of_le size
  have game' : ∀ F : Fin (g+b) → Fin h,C≤ inverseRidge s B ((Real.sqrt (h:ℝ) • V).submatrix F id) := by
    rw [eqsize]
    exact game
  have dummy := inverse_dummy_rows (b:=b) s hs B (Real.sqrt (h:ℝ) • V) f ⟨0,hh⟩
  have main := (game' _).trans dummy
  change C≤(b:ℝ)/s+inverseRidge s B X at main
  have gs : (g:ℝ)≤k := by exact_mod_cast size
  have error : (g:ℝ)^2*η/s^2≤(k:ℝ)^2*η/s^2 := by gcongr
  change C-_≤A⁻¹.trace/(n:ℝ)+(b:ℝ)/s
  linarith only [main,tangent,error]

end
end VolumePaper.FixedEnd

