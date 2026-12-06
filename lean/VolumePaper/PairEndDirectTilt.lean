import VolumePaper.PairEndDirectTiltCast
import VolumePaper.PairEndDirectTiltSelected
import VolumePaper.PairEndDirectTiltOrbit

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- Single actual real orientation protecting both kinds of pair under the
tilted pivot. All tail weights are arbitrary. Taking u²=θ gives the two
distinct tilted head values in the compact certificate. -/
theorem physical_direct_tilt {m : ℕ} (hm : 0<m) (v : Fin (m+2) → ℝ) (vp : ∀i,0<v i)
    (order : Antitone v) (mass : (∑i : Fin m,v i.succ.succ)=1) (u w : ℝ) (norm : u^2+w^2=1) :
    let a := v 0
    let b := v 1
    let b' := (u^2/a+w^2/b)⁻¹
    let t := elementary (fun i : Fin m => v i.succ.succ) 2
    min (2*(b'+t)/(b'+1))
      (a*b/(a*u^2+b*w^2)+(∑ i : Fin m, if (2 : ℕ) ≤ (i : ℕ) then v i.succ.succ else 0)) ≤ x v 2 := by
  let a := v 0
  let b := v 1
  let b' := (u^2/a+w^2/b)⁻¹
  let t := fun i : Fin m => v i.succ.succ
  let d : Fin (m+1) → ℝ := Fin.cons b' t
  have ap : 0<a := vp _
  have bp : 0<b := vp _
  have bp' : 0<b' := by
    apply inv_pos.mpr
    rw [div_eq_mul_inv,div_eq_mul_inv]
    have h := lt_min (inv_pos.mpr ap) (inv_pos.mpr bp)
    have p := mul_le_mul_of_nonneg_left (min_le_left a⁻¹ b⁻¹) (sq_nonneg u)
    have q := mul_le_mul_of_nonneg_left (min_le_right a⁻¹ b⁻¹) (sq_nonneg w)
    nlinarith only [h,p,q,congrArg (fun z => z*min a⁻¹ b⁻¹) norm]
  have dp (i) : 0<d i := Fin.cases bp' (fun j => vp _) i
  obtain ⟨Q,hQ,J,_,minQ,best⟩ := universal_maximin_attained (k:=1) (by omega) d dp
  let O := tiltedRows u w Q
  obtain ⟨ho,prec⟩ := tilted_rows_precision u w norm Q hQ v vp
  have suffix : ((orientation v O)⁻¹).submatrix Fin.succ Fin.succ=(orientation d Q)⁻¹ := by
    rw [inverse_orientation Q hQ d (fun i => (dp i).ne')]
    apply prec.trans
    congr 1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [d,b',a,b]
    · rfl
  have p := universal_y_positive (by omega : 1<m+1) d dp
  have rr := universal_singleton (by omega : 2≤m+1) d dp
  change x d 1/y d 1=1 at rr
  rw [div_eq_iff p.ne',one_mul] at rr
  have tot : ∑i,d i=b'+1 := by simpa only [d,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,show (∑i,t i)=1 from mass]
  have yy := universal_y_singleton d (by rw [tot]; positivity)
  have U := esp_two_moment t univ
  change 2*elementary t 2=(∑i,t i)^2-∑i,(t i)^2 at U
  rw [show (∑i,t i)=1 from mass,one_pow] at U
  rw [tot,Fin.sum_univ_succ] at yy
  change y d 1=b'+1-(b'^2+∑i,(t i)^2)/(b'+1) at yy
  have val : 2*(b'+elementary t 2)/(b'+1)=x d 1 := by
    rw [rr,yy]
    field_simp [show b'+1≠0 by linarith]
    nlinarith only [U]
  apply x_lower_of_orientation (by omega) v vp O ho
  intro I card
  by_cases zero : (0 : Fin (m+2))∈I
  · apply (min_le_left _ _).trans
    have cr : (I.erase 0).card=1 := by rw [card_erase_of_mem zero,card]
    obtain ⟨z,hz⟩ := card_eq_one.mp cr
    have zne : z≠0 := by
      intro eq
      subst z
      have h : (0 : Fin (m+2))∈I.erase 0 := by rw [hz]; simp
      exact (notMem_erase _ _ h)
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero zne
    have eqI : I={0,i.succ} := by rw [←insert_erase zero,hz]
    rw [eqI,pair_through_pivot _ _ _ suffix]
    exact val.le.trans (minQ.le.trans (best {i} (card_singleton _)))
  · apply (min_le_right _ _).trans
    let q (i : I) := i.val.pred (by intro e; exact zero (e ▸ i.property))
    have eq (i : I) : (q i).succ=i.val := Fin.succ_pred _ _
    apply collinear_succ_floor v vp order O ho I card u w norm (fun i => Q (q i) 0)
    · intro i
      rw [←eq i]
      rfl
    · intro i
      rw [←eq i]
      rfl

end
end VolumePaper.PairEnd

