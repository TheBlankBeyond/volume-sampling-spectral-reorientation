import VolumePaper.FixedEndUniformDesign
import VolumePaper.DetFourQuadratics

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical

private theorem diagonal_plus_gram_posDef {r k : ℕ}
    (a : Fin r → ℝ) (ha : ∀ i,0≤a i) (X : RMat k r)
    (unique : ∀ y : Fin r → ℝ, (∀ i,a i≠0 → y i=0) → X *ᵥ y=0 → y=0) :
    (diagonal a+Xᵀ*X).PosDef := by
  have hD : (diagonal a).PosSemidef := posSemidef_diagonal_iff.mpr ha
  have psd : (diagonal a+Xᵀ*X).PosSemidef :=
    hD.add (by simpa only [conjTranspose,star_trivial] using posSemidef_conjTranspose_mul_self X)
  apply Matrix.PosDef.of_dotProduct_mulVec_pos psd.isHermitian
  intro y hy
  have g : star y ⬝ᵥ ((Xᵀ*X)*ᵥ y) = ∑ j, (X*ᵥ y) j ^2 := by
    rw [←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
    simp [star_trivial,dotProduct,pow_two]
  have M : star y ⬝ᵥ ((diagonal a+Xᵀ*X)*ᵥ y) =
      (∑ i, a i*(y i)^2)+(∑ j, (X*ᵥ y) j ^2) := by
    rw [add_mulVec,dotProduct_add,g]
    simp only [star_trivial,dotProduct]
    congr 1
    apply sum_congr rfl
    intro i _
    simp [Matrix.mulVec,dotProduct,Matrix.diagonal_apply,ite_mul]
    ring
  rw [M]
  have h₀ : 0≤∑ i,a i*(y i)^2 := sum_nonneg (fun i _ => mul_nonneg (ha i) (sq_nonneg _))
  have h₁ : 0≤∑ j,(X*ᵥ y) j ^2 := sum_nonneg (fun _ _ => sq_nonneg _)
  by_contra! nn
  have h0 := (sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (ha i) (sq_nonneg (y i)))).mp
    (le_antisymm (by linarith only [nn,h₁]) h₀)
  have h1 := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((X*ᵥ y) j))).mp
    (le_antisymm (by linarith only [nn,h₀]) h₁)
  have nz (x : ℝ) (h : x^2=0) : x=0 :=
    (mul_eq_zero.mp (by simpa only [pow_two] using h)).elim id id
  exact hy (unique y
    (fun i hi => nz _ (Or.resolve_left (mul_eq_zero.mp (h0 i (mem_univ i))) hi))
    (funext (fun j => nz _ (h1 j (mem_univ j)))))

/-- A real Parseval frame always has a k-word with positive definite
regularized information when k covers the zero diagonal coordinates. -/
theorem feasible_kernel_word {m r k : ℕ} (hm : 0<m) (a : Fin r → ℝ)
    (ha : ∀ i,0≤a i) (hk : (univ.filter (fun i => a i=0)).card≤k)
    (W : RMat m r) (hW : Parseval W) :
    ∃ f : Fin k → Fin m, (diagonal a+(W.submatrix f id)ᵀ*(W.submatrix f id)).PosDef := by
  let Z : Finset (Fin r) := univ.filter (fun i => a i=0)
  let z := Z.card
  let e : Fin z ≃ Z := Fintype.equivOfCardEq (by simp [z])
  let en : Fin z ↪ Fin r := ⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h)⟩
  let U := W.submatrix id en
  have enI (j : Fin z) : a (en j)=0 := (mem_filter.mp (e j).property).2
  have hU : Parseval U := by
    ext i j
    have h := congrArg (fun A : Square r => A (en i) (en j)) hW
    simpa [U,Matrix.mul_apply,Matrix.one_apply,en.injective.eq_iff] using h
  obtain ⟨J,hJ,hdet⟩ := ProjectorLimit.parseval_hasBasis U hU
  let eJ : Fin z ≃ J := Fintype.equivOfCardEq (by simpa using hJ.symm)
  let B := U.submatrix (Subtype.val ∘ eJ) id
  have hB : B.det≠0 := by
    intro hz
    have H := VolumePaper.DetFour.mass_enum U J eJ
    change (gram U J).det=B.det^2 at H
    exact hdet (by rw [H,hz]; norm_num)
  let f (j : Fin k) : Fin m :=
    if hj : j.val<z then (eJ ⟨j.val,hj⟩).val else ⟨0,hm⟩
  refine ⟨f,diagonal_plus_gram_posDef a ha _ ?_⟩
  intro y hy hz
  let v (i : Fin z) := y (en i)
  have all (l : Fin m) :
      (∑ j : Fin z,W l (en j)*v j) = ∑ i : Fin r,W l i*y i := by
    let t (i : Fin r) := W l i*y i
    calc
      _ = ∑ i ∈ univ.map en,t i := (sum_map univ en t).symm
      _ = _ := sum_subset (subset_univ _) (fun i _ hi => by
        have h : a i≠0 := fun ez => hi (mem_map.mpr
          ⟨e.symm ⟨i,mem_filter.mpr ⟨mem_univ _,ez⟩⟩,mem_univ _,by simp [en]⟩)
        exact mul_eq_zero.mpr (Or.inr (hy i h)))
  have hBv : B*ᵥv=0 := by
    funext j
    have hi : j.val<k := j.isLt.trans_le hk
    have eq := congrFun hz ⟨j.val,hi⟩
    change (∑ i,W (f ⟨j.val,hi⟩) i*y i)=0 at eq
    simp only [f,dif_pos j.isLt,j.eta] at eq
    change (∑ i,W (eJ j).val (en i)*v i)=0
    rwa [all]
  have vz : v=0 := by
    have h : B⁻¹ *ᵥ (B *ᵥ v)=B⁻¹ *ᵥ (0:Fin z → ℝ) := congrArg (B⁻¹ *ᵥ ·) hBv
    rw [mulVec_mulVec,nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),one_mulVec,mulVec_zero] at h
    exact h
  funext i
  by_cases he : a i=0
  · let j := e.symm ⟨i,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    have hi : en j=i := by simp [en,j]
    have H := congrFun vz j
    simpa [v,hi] using H
  · exact hy i he

#print axioms feasible_kernel_word
end VolumePaper.FixedEnd
