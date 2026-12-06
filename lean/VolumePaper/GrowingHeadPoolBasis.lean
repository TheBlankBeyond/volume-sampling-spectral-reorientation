import VolumePaper.GrowingHeadPool
import VolumePaper.DesignRounding
import VolumePaper.GrowingHeadSelectedUpper

namespace VolumePaper.ExpansionSpectralMean
open Finset Matrix VolumePaper.Model VolumePaper.Design
noncomputable section

theorem pool_moment_gram {n d : ℕ} (U : RMat n d) (p : Fin n → ℝ) :
    weightedPoolMoment U p=Uᵀ*diagonal p*U := moment_gram p U

/-- Zero pad only the support of the common weights, and then whiten.
Every nonsingular selected row of the padded frame has an original label. -/
theorem weighted_pool_basis {n k N : ℕ} (hN : k<N)
    (U : RMat n k) (p : Fin n → ℝ) (hp : ∀ i,0≤p i)
    (size : (univ.filter (fun i => 0<p i)).card≤N) {c : ℝ} (hc : 0<c)
    (hG : (weightedPoolMoment U p-c • (1 : Square k)).PosDef) :
    ∃ (I : Finset (Fin n)) (e : Fin k ≃ I), I.card=k ∧
      let f := (Subtype.val : I → Fin n) ∘ e
      let X := diagonal (fun j => Real.sqrt (p (f j)))*U.submatrix f id
      X.det≠0 ∧ c*(X*Xᵀ)⁻¹.trace≤(N:ℝ)*beta k := by
  classical
  let S := univ.filter (fun i => 0<p i)
  let Tail : RMat n k := diagonal (fun j => Real.sqrt (p j))*U
  obtain ⟨emb⟩ : Nonempty (S ↪ Fin N) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe,Fintype.card_fin]; exact size)
  let W : RMat N k := fun j l =>
    if h : j ∈ Set.range emb then Tail (Classical.choose h).val l else 0
  have lab (i : S) : W (emb i)=Tail i.val := by
    funext l
    have h : emb i ∈ Set.range emb := ⟨i,rfl⟩
    rw [show W (emb i) l=Tail (Classical.choose h).val l by simp only [W,dif_pos h],
      emb.injective (Classical.choose_spec h)]
  have z (j : Fin N) (h : j ∉ Set.range emb) : W j=0 := by
    funext l
    exact dif_neg h
  have eG : Wᵀ*W=weightedPoolMoment U p := by
    rw [pool_moment_gram]
    ext l r
    rw [Matrix.mul_apply]
    have ee (j : Fin N) : j∈univ.map emb ↔ j∈Set.range emb := by simp [Set.mem_range]
    rw [←sum_subset (subset_univ (univ.map emb)) (fun j _ no => by
      have zh := z j (fun t => no ((ee _).mpr t))
      simp [Matrix.transpose_apply,zh])]
    rw [sum_map]
    simp only [Matrix.transpose_apply,lab]
    rw [sum_coe_sort S (fun i => Tail i l*Tail i r),Matrix.mul_apply]
    have small (j : Fin n) (hj : j∉S) : p j=0 := by
      have h : ¬0<p j := by simpa [S] using hj
      exact le_antisymm (le_of_not_gt h) (hp j)
    rw [←sum_subset (subset_univ S) (fun j _ hj => by simp [small j hj,Matrix.mul_diagonal])]
    apply sum_congr rfl
    intro j _
    simp [Tail,Matrix.mul_diagonal,Matrix.diagonal_mul]
    calc
      _ = (Real.sqrt (p j)*Real.sqrt (p j))*(U j l*U j r) := by ring
      _ = _ := by rw [Real.mul_self_sqrt (hp j)]; ring
  obtain ⟨T,hT,parseval,white⟩ := whitening W hc (eG.symm ▸ hG)
  let V := W*T
  obtain ⟨J,JC,JD,Jmin⟩ := exists_min_basis V (ProjectorLimit.parseval_hasBasis V parseval)
  have mem : basisCost V ∈ tupleCosts V := by
    rw [tupleCosts_eq_physicalCosts]
    exact ⟨J,JC,JD,Jmin⟩
  obtain ⟨j,jd,eq⟩ := mem
  let R := W.submatrix j id
  have decomp : V.submatrix j id=R*T := rfl
  change (V.submatrix j id).det≠0 at jd
  rw [decomp,Matrix.det_mul] at jd
  have rd : R.det≠0 := left_ne_zero_of_mul jd
  have points (i : Fin k) : j i ∈ Set.range emb := by
    by_contra no
    apply rd
    exact Matrix.det_eq_zero_of_row_eq_zero i (fun l => congrFun (z (j i) no) l)
  have chosen (i : Fin k) : emb (Classical.choose (points i))=j i := Classical.choose_spec (points i)
  let f (i : Fin k) : Fin n := (Classical.choose (points i)).val
  have inj : Function.Injective f := by
    intro i j' he
    by_contra ne
    apply rd
    apply Matrix.det_zero_of_row_eq ne
    funext l
    have hh : (Classical.choose (points i) : S) = Classical.choose (points j') := Subtype.ext he
    have x := congrArg emb hh
    rw [chosen,chosen] at x
    exact congrArg (fun t => W t l) x
  let I := univ.image f
  have card : I.card=k := by simp [I,card_image_of_injective,inj]
  let e : Fin k ≃ I := Equiv.ofBijective (fun i => ⟨f i,mem_image.mpr ⟨i,mem_univ i,rfl⟩⟩)
    ⟨fun _ _ h => inj (congrArg (fun item : I => item.val) h),fun x => by
      obtain ⟨i,_,h⟩ := mem_image.mp x.property
      exact ⟨i,Subtype.ext h⟩⟩
  have xe : diagonal (fun i => Real.sqrt (p (f i)))*U.submatrix f id=R := by
    ext i j'
    have e' := congrFun (lab (Classical.choose (points i))) j'
    rw [chosen] at e'
    simpa only [f,Tail,R,diagonal_mul,submatrix_apply,id_eq] using e'.symm
  have upper := le_csSup (designValues_bddAbove k)
    ⟨N,_,Real.sqrt N • V,uniform_law (by omega : 0<N) V parseval,rfl⟩
  have hNp : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  rw [basisCost_scale V (Real.sqrt_pos.mpr hNp).ne',Real.sq_sqrt hNp.le,←div_eq_inv_mul] at upper
  change basisCost V/(N:ℝ)≤beta k at upper
  have wb := (white R rd).trans (eq ▸ ((div_le_iff₀ hNp).mp upper))
  refine ⟨I,e,card,?_⟩
  change (diagonal (fun i => Real.sqrt (p (f i)))*U.submatrix f id).det≠0 ∧
    c*((diagonal (fun i => Real.sqrt (p (f i)))*U.submatrix f id)*
      (diagonal (fun i => Real.sqrt (p (f i)))*U.submatrix f id)ᵀ)⁻¹.trace≤_ 
  rw [xe]
  exact ⟨rd,by simpa [mul_comm (beta k)] using wb⟩

#print axioms weighted_pool_basis

end
end VolumePaper.ExpansionSpectralMean
