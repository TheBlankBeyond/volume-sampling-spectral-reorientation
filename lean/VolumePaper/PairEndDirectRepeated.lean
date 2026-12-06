import VolumePaper.MultiEndHidden
import VolumePaper.MultiEndTailAll

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.MultiEnd
open scoped BigOperators Classical
noncomputable section

/-- If the selected labels occupy too few groups, the physical residual
retains the smallest head variance and the full tail beyond its largest r
atoms. This covers every repeated-bin pair as well as higher-count repeats. -/
theorem repeated_group_residual {r m N : ℕ} (v : Fin (r+m) → ℝ) (pos : ∀i,0<v i) (order : Antitone v)
    (O : Square (r+m)) (orth : Orthogonal O) (I : Finset (Fin (r+m))) (card : I.card=r)
    (src : I → Fin N) (c : I → ℝ) (U : RMat N r) (b : ℝ) (bp : 0<b)
    (prior : ∀j : Fin r,b≤v (j.castAdd m))
    (sig : ∀ x : I,∀j : Fin r,O x (j.castAdd m)=c x*U (src x) j)
    (few : (univ.image src).card<r) :
    b+(∑i : Fin m,if r ≤ i.val then v (i.natAdd r) else 0)≤residual (orientation v O) I := by
  let S := univ.image src
  let Q : RMat S.card r := U.submatrix (fun j => (S.equivFin.symm j).val) id
  obtain ⟨w,wn,kw⟩ := short_block_kernel Q few
  let e := I.equivFin.symm
  let X : RMat I.card r := fun i j => c (e i)*U (src (e i)) j
  have kill : X*ᵥw=0 := by
    funext i
    let p : S := ⟨src (e i),mem_image_of_mem src (mem_univ _)⟩
    have h := congrFun kw (S.equivFin p)
    change (∑a,U ((S.equivFin.symm (S.equivFin p)).val) a*w a)=0 at h
    simp only [Equiv.symm_apply_apply] at h
    change (∑a,(c (e i)*U (src (e i)) a)*w a)=0
    simp only [mul_assoc,←mul_sum,show (∑a,U (src (e i)) a*w a)=0 from h,mul_zero]
  obtain ⟨C,per⟩ := physical_row_errors v pos O orth I
  have floor := physical_tail_plus_head_all v pos order O orth I card
  simp only [per] at floor
  apply le_trans _ floor
  refine add_le_add ?_ le_rfl
  apply physical_hidden_block v pos O I C (Fin.castAddEmb m) e.toEmbedding X bp prior _ _ ⟨w,wn,kill⟩
  · intro i j
    exact sig _ _
  · intro x h
    exact False.elim (h (e.surjective x))

end
end VolumePaper.PairEnd
