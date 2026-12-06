import VolumePaper.ProjectorLimit
import VolumePaper.MatchedOrbit
import VolumePaper.FixedEndChartFit

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model
noncomputable section

/-- The exact hard spectral rows can always be fitted with k physical
columns whenever their number is at most k. The remaining selected
columns are filled with distinct labels from the ambient complement. -/
theorem chart_basis_fits_hard {n k : ℕ} (H : Finset (Fin n))
    (hk : H.card≤k) (kn : k≤n) (O : Square n) (hO : Orthogonal O) :
    ∃ I : Finset (Fin n), I.card=k ∧
      ∃ D : Matrix I (Fin n) ℝ,
        (Oᵀ.submatrix (fun i : H => i.val) (fun j : I => j.val))*D =
          Oᵀ.submatrix (fun i : H => i.val) id := by
  classical
  let eH : Fin H.card ≃ H := (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
  let e : Fin H.card ↪ Fin n :=
    eH.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  let U := O.submatrix id e
  obtain ⟨J,jh,jdet⟩ := ProjectorLimit.parseval_hasBasis U (compressed_orthogonal_parseval e O hO)
  have room : k-H.card≤Jᶜ.card := by
    rw [card_compl,Fintype.card_fin,jh]
    omega
  obtain ⟨A,hA,hcard⟩ := exists_subset_card_eq room
  let I := J∪A
  have jI : J⊆I := subset_union_left
  have dis : Disjoint J A := disjoint_left.mpr (fun j hj ha => (mem_compl.mp (hA ha)) hj)
  have iI : I.card=k := by
    rw [card_union_of_disjoint dis,jh,hcard]
    omega
  let eJ : Fin H.card ≃ J :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe J).trans jh)).symm
  let G := (rows U J).submatrix eJ id
  have gm : (gram U J).submatrix eJ eJ=G*Gᵀ := by
    ext i j
    simp [gram,rows,G,Matrix.submatrix_apply,Matrix.mul_apply]
  have zd := Matrix.det_submatrix_equiv_self eJ (gram U J)
  rw [gm,det_mul,det_transpose] at zd
  have gd : G.det≠0 := by
    intro z
    exact jdet (by rw [←zd,z,zero_mul])
  let B := Oᵀ.submatrix e id
  let C := Gᵀ⁻¹*B
  have solve : Gᵀ*C=B := by
    have nz : (Gᵀ).det≠0 := by simpa using gd
    rw [show C=Gᵀ⁻¹*B from rfl,←Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nz),Matrix.one_mul]
  let g : Fin H.card → I := fun j => ⟨(eJ j).val,jI (eJ j).property⟩
  let P := (1 : Matrix I I ℝ).submatrix id g
  let Z := Oᵀ.submatrix (fun i : H => i.val) (fun j : I => j.val)
  let D := P*C
  refine ⟨I,iI,D,?_⟩
  have prj : (Z.submatrix eH id)*P=Gᵀ := by
    rw [show P=(1 : Matrix I I ℝ).submatrix (Equiv.refl I) g from rfl,mul_submatrix_one]
    rfl
  change Z*(P*C)=_
  have eq : (Z*(P*C)).submatrix eH id=B := by
    change (Z.submatrix eH id)*(P*C)=B
    rw [←Matrix.mul_assoc,prj,solve]
  ext i j
  obtain ⟨i,rfl⟩ := eH.surjective i
  exact congrFun (congrFun eq i) j

#print axioms chart_basis_fits_hard

end
end VolumePaper.FixedEnd
