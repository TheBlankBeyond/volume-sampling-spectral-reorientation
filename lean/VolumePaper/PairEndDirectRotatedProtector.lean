import VolumePaper.PairEndDirectRotatedSpectrum
import VolumePaper.PairEndDirectTightCorrection
import VolumePaper.PairEndDirectPhysicalFloor
import VolumePaper.PairEndDirectRepeated
import VolumePaper.PairEndDirectSelections

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.MultiEnd
open scoped BigOperators Classical
noncomputable section

/-- Quantitative bound on the true finite maximin for a prescribed real
partition of the positive tail. A single orientation protects all distinct
physical subsets, including repeated groups and arbitrary row choices. -/
theorem grouped_rotated_physical_comparisons {m : ℕ} (d : Fin (2+1) → ℕ)
    (f : (Fin (2+1) ⊕ (Σ i,Fin (d i))) ≃ Fin (2+m))
    (first : ∀j : Fin 2,f (.inl j.castSucc)=j.castAdd m)
    (v : Fin (2+m) → ℝ) (vp : ∀j,0<v j) (order : Antitone v) (A b g : ℝ)
    (reserve : v (f (.inl (Fin.last 2)))=A) (bp : 0<b) (gp : 0≤g)
    (head : ∀j : Fin 2,b≤v (j.castAdd m))
    (cap : ∀j,j∉matchedPositions (Fin.castAddEmb m : Fin 2 ↪ Fin (2+m)) → v j≤A)
    (tailmass : (∑j,if j∈matchedPositions (Fin.castAddEmb m : Fin 2 ↪ Fin (2+m)) then 0 else v j)=1)
    (mass : A+(∑i,∑j : Fin (d i),v (f (.inr ⟨i,j⟩)))=1)
    (loads : ∀i,g≤∑j : Fin (d i),v (f (.inr ⟨i,j⟩))) :
    let t (i : Fin (2+1)) := ∑j : Fin (d i),v (f (.inr ⟨i,j⟩))
    ∃z : ℝ,0<z ∧ (∑i,(A+t i)/(z+2*(A+t i)))=1 ∧
      ∀L : ℝ,(∀Q : Square 2,Q.trace=1+z → (Q-g • 1).PosSemidef → Q 1 1≤3*(1+z)/4-g/2 →
        L≤1+Q.trace-((diagonal (fun j : Fin 2 => v (j.castAdd m))+Q)⁻¹*(Q*Q+A • Q)).trace) →
      min (b+(∑i : Fin m,if 2 ≤ i.val then v (i.natAdd 2) else 0)) L≤x v 2 := by
  let p := (pileAxes d).symm.trans f
  let hd := (Fin.castAddEmb m : Fin 2 ↪ Fin (2+m))
  let q := fun j : Fin (2+m) => (f.symm j).elim (fun h => if h=Fin.last 2 then A else 0)
    (fun u => v (f (.inr u)))
  let w := fun j => if j∈matchedPositions hd then 0 else v j
  have same : q=w := by
    funext j
    obtain ⟨s,rfl⟩ := f.surjective j
    cases s with
    | inl y =>
      refine Fin.lastCases ?_ (fun a => ?_) y
      · have miss : f (.inl (Fin.last 2))∉matchedPositions hd := by
          intro h
          obtain ⟨i,_,hi⟩ := mem_map.mp h
          change i.castAdd m=f (.inl (Fin.last 2)) at hi
          rw [←first] at hi
          exact Fin.castSucc_ne_last i (Sum.inl.inj (f.injective hi))
        simp only [q,w,Equiv.symm_apply_apply,Sum.elim_inl,if_pos rfl,if_true,if_neg miss,reserve]
      · have mem : f (.inl a.castSucc)∈matchedPositions hd := by
          rw [first]; exact mem_map.mpr ⟨a,mem_univ _,rfl⟩
        simp only [q,w,Equiv.symm_apply_apply,Sum.elim_inl,if_neg (Fin.castSucc_ne_last a),if_pos mem]
    | inr u =>
      have miss : f (.inr u)∉matchedPositions hd := by
        intro h
        obtain ⟨j,_,hj⟩ := mem_map.mp h
        change j.castAdd m=f (.inr u) at hj
        rw [←first] at hj
        exact Sum.inl_ne_inr (f.injective hj)
      simp [q,w,miss]
  obtain ⟨z,O,V,c,zp,root,ho,_,entry,protect⟩ := physical_rotated_group_spectrum d p f v vp A
    reserve mass g gp loads
  refine ⟨z,zp,root,?_⟩
  intro L compare
  apply x_lower_of_orientation (Nat.le_add_right _ _) v vp O ho _
  intro I card
  let src := fun x : I => (p.symm x.val).1
  obtain few|⟨l,row,e,lab⟩ := split_group_support d p I card
  · apply (min_le_left _ _).trans
    apply repeated_group_residual v vp order O ho I card src (fun x => c _ (p.symm x.val).2)
      (V.submatrix id Fin.castSucc) b bp head _ few
    intro x j
    have H := entry (p.symm x.val).1 (p.symm x.val).2 j.castSucc
    simpa only [Sigma.eta,Equiv.apply_symm_apply,first,src,Matrix.submatrix_apply,id_eq] using H
  · apply (min_le_right _ _).trans
    let obs := fun j => (e j).val
    let X := O.submatrix obs hd
    let T := orientation w O
    let Q := X⁻¹*T.submatrix obs obs*X⁻¹ᵀ
    have eo : obs=fun j => p ⟨l.succAbove j,row j⟩ := funext lab
    have he : (fun j : Fin 2 => f (.inl j.castSucc))=hd := funext first
    have prot := protect l row
    change (O.submatrix (fun j => p ⟨l.succAbove j,row j⟩) _).det≠0 ∧ _ at prot
    rw [←eo,he] at prot
    change X.det≠0 ∧ (X⁻¹*(orientation q O).submatrix obs obs*X⁻¹ᵀ).trace=1+z ∧
      (X⁻¹*(orientation q O).submatrix obs obs*X⁻¹ᵀ-g • 1).PosSemidef ∧
      (X⁻¹*(orientation q O).submatrix obs obs*X⁻¹ᵀ) 1 1≤3*(1+z)/4-g/2 at prot
    rw [same] at prot
    obtain ⟨unit,eta,qfloor,rot⟩ := prot
    have lower := actual_interpolation_correction v vp O ho hd I e A (reserve ▸ (vp _).le) cap unit
    change (∑j,w j)+Q.trace-((diagonal (fun j : Fin 2 => v (j.castAdd m))+Q)⁻¹*(Q*Q+A • Q)).trace≤_ at lower
    rw [show (∑j,w j)=1 from tailmass] at lower
    exact (compare Q eta qfloor rot).trans lower

end
end VolumePaper.PairEnd


