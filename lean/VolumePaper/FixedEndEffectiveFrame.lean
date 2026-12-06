import VolumePaper.FixedEndThinning
import VolumePaper.FixedEndInverseRidge

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model
open scoped BigOperators Classical
noncomputable section

/-- Physical thinning with an actual injective map of n boxes into the
N original row labels, exact covariance, and the common dilation factor. -/
theorem thin_virtual_frame {N n r : ℕ} (nN : n≤N) (room : (r+1).choose 2<n)
    (V : RMat N r) (cov : Vᵀ*V=(N:ℝ) • (1 : Square r)) :
    let B := n-(r+1).choose 2
    ∃ (e : Fin n ↪ Fin N) (d : Fin n → ℝ) (W : RMat n r),
      (∀ i,0≤d i ∧ d i≤1) ∧ Wᵀ*W=(n:ℝ) • (1 : Square r) ∧
        ∀ i j,W i j=Real.sqrt ((n:ℝ)/(B:ℝ))*d i*V (e i) j := by
  let B := n-(r+1).choose 2
  have np : 0<n := lt_of_le_of_lt (Nat.zero_le _) room
  have bp : 0<B := Nat.sub_pos_of_lt room
  have pint : ∀ a b, ∑ i,V i a*V i b=if a=b then (N:ℝ) else 0 := by
    intro a b
    have X := congrArg (fun M : Square r => M a b) cov
    by_cases e : a=b <;> simp [Matrix.mul_apply,e] at X ⊢ <;> exact X
  obtain ⟨t,ht,weighted,support⟩ := thin_frame_rows (np.trans_le nN) V pint B
    ((Nat.sub_le _ _).trans nN)
  let S := univ.filter (fun j => 0<t j)
  have small : S.card≤n := by
    apply support.trans
    dsimp [B]
    omega
  obtain ⟨I,contains,_,ic⟩ := exists_subsuperset_card_eq (subset_univ S) small (by simpa using nN)
  let E : Fin n ≃ I := (Fintype.equivFinOfCardEq (by simpa using ic)).symm
  let e := E.toEmbedding.trans (Function.Embedding.subtype (·∈I))
  let d (j : Fin n) := Real.sqrt (t (e j))
  let c := (n:ℝ)/(B:ℝ)
  let W : RMat n r := fun i j => Real.sqrt c*d i*V (e i) j
  have br : 0<(B:ℝ) := by exact_mod_cast bp
  have cp : 0≤c := div_nonneg (Nat.cast_nonneg _) br.le
  have wgt (a b : Fin r) : (∑ j:Fin n,t (e j)*(V (e j) a*V (e j) b))=
      if a=b then (B:ℝ) else 0 := by
    rw [←weighted]
    let z (j : Fin N) := t j*(V j a*V j b)
    change (∑ j,z (E j).val)=∑ j,z j
    rw [Equiv.sum_comp E (fun j : I => z j.val),←Finset.sum_subtype I (by simp) z]
    apply sum_subset (subset_univ _)
    intro j _ non
    have zero : t j=0 := le_antisymm (le_of_not_gt (fun h => non (contains (mem_filter.mpr ⟨mem_univ _,h⟩)))) (ht.1 j)
    simp [z,zero]
  refine ⟨e,d,W,fun i => ⟨Real.sqrt_nonneg _,Real.sqrt_le_one.mpr (ht.2 _)⟩,?_,fun _ _ => rfl⟩
  ext a b
  rw [Matrix.mul_apply,Matrix.smul_apply]
  have eq (i : Fin n) : Wᵀ a i*W i b=c*(t (e i)*(V (e i) a*V (e i) b)) := by
    change (Real.sqrt c*Real.sqrt (t (e i))*V (e i) a)*(Real.sqrt c*Real.sqrt (t (e i))*V (e i) b)=_
    calc
      _ = (Real.sqrt c)^2*((Real.sqrt (t (e i)))^2*(V (e i) a*V (e i) b)) := by ring
      _ = _ := by rw [Real.sq_sqrt cp,Real.sq_sqrt (ht.1 _)]
  simp_rw [eq]
  rw [←Finset.mul_sum,wgt]
  by_cases same : a=b
  · subst b; simp [c,br.ne']
  · simp [same]

end
end VolumePaper.FixedEnd

