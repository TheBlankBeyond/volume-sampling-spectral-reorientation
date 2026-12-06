import VolumePaper.FixedEndPairFlatCompletion
import VolumePaper.PairEndDirectPrescribedBasis

namespace VolumePaper.FixedEnd.PairLocal
open Matrix Finset VolumePaper.Model VolumePaper.PairTail VolumePaper.PairEnd
open scoped BigOperators
noncomputable section

/-- Arbitrary positive group sizes, exact spectral labels, and one
physical orthogonal orientation. All cross-group noise entries vanish,
and the same-group noise entries obey the simultaneous diagonal caps. -/
theorem grouped_inverse_head_orbit {m n : ℕ} (d : Fin m→ℕ)
    (e : (Σ g,Fin (d g+1))≃Fin n) (f : (Fin m ⊕ (Σ g,Fin (d g)))≃Fin n)
    (w : Fin n→ℝ) (wp : ∀i,0≤w i) (sort : ∀g,Antitone (fun j => w (f (.inr ⟨g,j⟩))))
    (V : Square m) (ho : Orthogonal V) :
    let a := fun k => w (f (.inl k))
    let N := fun g => ((d g+1:ℕ):ℝ)
    let T := fun g => ∑j : Fin (d g),w (f (.inr ⟨g,j⟩))
    ∃ (O : Square n) (U : ∀g,Square (d g+1)),Orthogonal O ∧
      (∀g r,0≤U g r r ∧ U g r r≤(1+4/(d g:ℝ))*T g) ∧
      (∀g r s,|U g r s|≤(U g r r+U g s s)/2) ∧
      (∀g r s,N g*orientation w O (e ⟨g,r⟩) (e ⟨g,s⟩)=orientation a V g g+U g r s) ∧
      ∀g k,g≠k → ∀r s,Real.sqrt (N g)*Real.sqrt (N k)*orientation w O (e ⟨g,r⟩) (e ⟨k,s⟩)=orientation a V g k := by
  classical
  let u (g : Fin m) (j : Fin (d g)) := w (f (.inr ⟨g,j⟩))
  let a (k : Fin m) := w (f (.inl k))
  let N (g : Fin m) : ℝ := (d g+1:ℕ)
  let c (g : Fin m) := 1/Real.sqrt (N g)
  choose H hH flat bound using fun g => flat_group_completion (u g) (fun j => wp _) (sort g)
  obtain ⟨O,hO,head,own,other⟩ := prescribed_pile_basis d e f H hH V ho
  let Z (g : Fin m) (r s : Fin (d g+1)) := ∑ j,u g j*H g r j.succ*H g s j.succ
  let U (g : Fin m) : Square (d g+1) := fun r s => N g*Z g r s
  have pos (g : Fin m) : 0<N g := by dsimp [N]; positivity
  have roots (g : Fin m) : 0<Real.sqrt (N g) := Real.sqrt_pos.mpr (pos g)
  have allentries (g k : Fin m) (r : Fin (d g+1)) (s : Fin (d k+1)) :
      orientation w O (e ⟨g,r⟩) (e ⟨k,s⟩) = c g*c k*orientation a V g k+
        ∑ l : (Σ l,Fin (d l)),O (e ⟨g,r⟩) (f (.inr l))*w (f (.inr l))*O (e ⟨k,s⟩) (f (.inr l)) := by
    rw [pairtail_orient_entry,←f.sum_comp,Fintype.sum_sum_type,pairtail_orient_entry]
    apply congrArg (·+_)
    rw [mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [head,head,flat,flat]
    dsimp [c,a,N]
    ring
  refine ⟨O,U,hO,?_,?_,?_,?_⟩
  · intro g r
    have id : Z g r r=∑j,u g j*(H g r j.succ)^2 := sum_congr rfl (fun _ _ => by ring)
    change 0≤N g*Z g r r ∧ N g*Z g r r≤_
    rw [id]
    exact ⟨mul_nonneg (pos _).le (sum_nonneg (fun j _ => mul_nonneg (wp _) (sq_nonneg _))),bound _ _⟩
  · intro g r s
    have z : |Z g r s|≤(Z g r r+Z g s s)/2 := by
      apply abs_le.mpr
      constructor
      · have h := sum_nonneg (s:=univ) (fun (j : Fin (d g)) _ =>
          mul_nonneg (show 0≤u g j from wp _) (sq_nonneg (H g r j.succ+H g s j.succ)))
        dsimp only [Z]
        have id : (∑j,u g j*(H g r j.succ+H g s j.succ)^2)=Z g r r+2*Z g r s+Z g s s := by
          simp only [Z,mul_sum,←sum_add_distrib]
          exact sum_congr rfl (fun _ _ => by ring)
        linarith only [id,h]
      · have h := sum_nonneg (s:=univ) (fun (j : Fin (d g)) _ =>
          mul_nonneg (show 0≤u g j from wp _) (sq_nonneg (H g r j.succ-H g s j.succ)))
        have id : (∑j,u g j*(H g r j.succ-H g s j.succ)^2)=Z g r r-2*Z g r s+Z g s s := by
          simp only [Z,mul_sum,←sum_sub_distrib,←sum_add_distrib]
          exact sum_congr rfl (fun _ _ => by ring)
        linarith only [id,h]
    change |N g*Z g r s|≤(N g*Z g r r+N g*Z g s s)/2
    rw [abs_mul,abs_of_pos (pos _)]
    nlinarith only [mul_le_mul_of_nonneg_left z (pos g).le]
  · intro g r s
    rw [allentries,Fintype.sum_sigma,Finset.sum_eq_single g]
    · simp only [own,show ∀j,w (f (.inr ⟨g,j⟩))=u g j from fun _ => rfl]
      have factor : N g*(c g*c g)=1 := by
        dsimp only [c]
        rw [one_div_mul_one_div,Real.mul_self_sqrt (pos _).le,one_div,mul_inv_cancel₀ (pos _).ne']
      change N g*(c g*c g*orientation a V g g+_)=orientation a V g g+N g*Z g r s
      rw [mul_add,←mul_assoc,factor,one_mul]
      congr 2
      exact sum_congr rfl (fun _ _ => by ring)
    · intro k _ ne
      exact sum_eq_zero (fun j _ => by rw [other g k ne.symm]; ring)
    · simp
  · intro g k ne r s
    rw [allentries,Fintype.sum_sigma]
    have term (l : Fin m) (j : Fin (d l)) :
        O (e ⟨g,r⟩) (f (.inr ⟨l,j⟩))*w (f (.inr ⟨l,j⟩))*O (e ⟨k,s⟩) (f (.inr ⟨l,j⟩))=0 := by
      by_cases h : g=l
      · subst l; rw [other k g ne.symm]; ring
      · rw [other g l h]; ring
    simp only [term,sum_const_zero,add_zero]
    dsimp only [c]
    field_simp [(roots g).ne',(roots k).ne']
    rfl

end
end VolumePaper.FixedEnd.PairLocal

