import VolumePaper.PairEndDirectPhysicalSpectrum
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
theorem grouped_direct_physical_floor {r m : ℕ} (hr : 2<r+1) (d : Fin (r+1) → ℕ)
    (f : (Fin (r+1) ⊕ (Σ i,Fin (d i))) ≃ Fin (r+m))
    (first : ∀j : Fin r,f (.inl j.castSucc)=j.castAdd m)
    (v : Fin (r+m) → ℝ) (vp : ∀j,0<v j) (order : Antitone v) (A b g : ℝ)
    (reserve : v (f (.inl (Fin.last r)))=A) (bp : 0<b) (gp : 0≤g)
    (head : ∀j : Fin r,b≤v (j.castAdd m))
    (cap : ∀j,j∉matchedPositions (Fin.castAddEmb m : Fin r ↪ Fin (r+m)) → v j≤A)
    (tailmass : (∑j,if j∈matchedPositions (Fin.castAddEmb m : Fin r ↪ Fin (r+m)) then 0 else v j)=1)
    (mass : A+(∑i,∑j : Fin (d i),v (f (.inr ⟨i,j⟩)))=1)
    (loads : ∀i,g≤∑j : Fin (d i),v (f (.inr ⟨i,j⟩))) :
    let t (i : Fin (r+1)) := ∑j : Fin (d i),v (f (.inr ⟨i,j⟩))
    ∃z : ℝ,0<z ∧ (∑i,(A+t i)/(z+2*(A+t i)))=1 ∧
      min (b+(∑i : Fin m,if r ≤ i.val then v (i.natAdd r) else 0))
        (1+(1+z)-(((1+z)-((r:ℝ)-1)*g)^2+((r:ℝ)-1)*g^2+A*(1+z))/b)≤x v r := by
  let p := (pileAxes d).symm.trans f
  let hd := (Fin.castAddEmb m : Fin r ↪ Fin (r+m))
  let q := fun j : Fin (r+m) => (f.symm j).elim (fun h => if h=Fin.last r then A else 0)
    (fun u => v (f (.inr u)))
  let w := fun j => if j∈matchedPositions hd then 0 else v j
  have same : q=w := by
    funext j
    obtain ⟨s,rfl⟩ := f.surjective j
    cases s with
    | inl y =>
      refine Fin.lastCases ?_ (fun a => ?_) y
      · have miss : f (.inl (Fin.last r))∉matchedPositions hd := by
          intro h
          obtain ⟨i,_,hi⟩ := mem_map.mp h
          change i.castAdd m=f (.inl (Fin.last r)) at hi
          rw [←first] at hi
          exact Fin.castSucc_ne_last i (Sum.inl.inj (f.injective hi))
        simp [q,w,miss,reserve]
      · have mem : f (.inl a.castSucc)∈matchedPositions hd := by
          rw [first]; exact mem_map.mpr ⟨a,mem_univ _,rfl⟩
        simp [q,w,mem,Fin.castSucc_ne_last]
    | inr u =>
      have miss : f (.inr u)∉matchedPositions hd := by
        intro h
        obtain ⟨j,_,hj⟩ := mem_map.mp h
        change j.castAdd m=f (.inr u) at hj
        rw [←first] at hj
        exact Sum.inl_ne_inr (f.injective hj)
      simp [q,w,miss]
  obtain ⟨z,O,V,c,zp,root,ho,_,entry,protect⟩ := physical_equalized_group_spectrum hr d p f v vp A
    reserve mass g gp loads
  refine ⟨z,zp,root,x_lower_of_orientation (Nat.le_add_right _ _) v vp O ho _ ?_⟩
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
    have he : (fun j : Fin r => f (.inl j.castSucc))=hd := funext first
    have prot := protect l row
    change (O.submatrix (fun j => p ⟨l.succAbove j,row j⟩) _).det≠0 ∧ _ at prot
    rw [←eo,he] at prot
    change X.det≠0 ∧ (X⁻¹*(orientation q O).submatrix obs obs*X⁻¹ᵀ).trace=1+z ∧
      (X⁻¹*(orientation q O).submatrix obs obs*X⁻¹ᵀ-g • 1).PosSemidef at prot
    rw [same] at prot
    obtain ⟨unit,eta,qfloor⟩ := prot
    have lower := actual_cross_support_floor v vp O ho hd I e b A bp (reserve ▸ (vp _).le) head cap unit
    change (∑j,w j)+Q.trace-((Q*Q).trace+A*Q.trace)/b≤_ at lower
    change Q.trace=1+z at eta
    have sq := trace_square_from_floor Q g qfloor
    rw [eta] at sq lower
    rw [show (∑j,w j)=1 from tailmass] at lower
    apply le_trans _ lower
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_right _ bp.le
    exact add_le_add sq le_rfl

end
end VolumePaper.PairEnd
