import VolumePaper.MultiEndGaussianConditional
import VolumePaper.MultiEndDistances

namespace VolumePaper.MultiEnd
open Finset Matrix VolumePaper.Model
open scoped BigOperators

def rawColumns {s t : ℕ} (a : Fin s → EuclideanSpace ℝ (Fin t)) : RMat t s :=
  fun i j => a j i

/-- Every physical predictor gives an upper bound on the actual
least-squares column distance without a rank assumption. -/
theorem raw_distance_le_energy {s t : ℕ} (a : Fin s → EuclideanSpace ℝ (Fin t))
    (j : Fin s) (c : Fin s → ℝ) (hj : c j=1) :
    columnDistanceSq (rawColumns a) j≤‖∑i,c i • a i‖^2 := by
  let M := rawColumns a
  have coords (q : Fin t) : (∑i,c i • a i) q=(M*ᵥc) q := by
    let L := PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin t => ℝ) q
    change L (∑i,c i • a i)=_
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    exact sum_congr rfl (fun i _ => mul_comm _ _)
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [coords,pow_two]
  unfold columnDistanceSq
  refine csInf_le ⟨0,?_⟩ ?_
  swap
  · exact ⟨c,hj,rfl⟩
  rintro _ ⟨v,_,rfl⟩
  exact sum_nonneg (fun _ _ => mul_self_nonneg _)

/-- A block of large leave-one-out distances in a physical Gram implies the
Gaussian specified-column event after enumerating exactly the same rows. -/
theorem batch_of_large_distances {s t r h : ℕ} (a : Fin s → EuclideanSpace ℝ (Fin t))
    (e : Fin r ⊕ Fin h ≃ Fin s) (T : ℝ)
    (large : ∀i : Fin h,T≤columnDistanceSq (rawColumns a) (e (.inr i))) :
    (fun i => a (e (.inr i)))∈simultaneousDistanceEvent (fun j => a (e (.inl j))) T := by
  intro i c hi
  let w := c ∘ e.symm
  have z : w (e (.inr i))=1 := by simpa [w] using hi
  apply (large i).trans ((raw_distance_le_energy a _ w z).trans_eq ?_)
  congr 2
  rw [←e.sum_comp (fun j => w j • a j)]
  apply sum_congr rfl
  rintro (j|j) _ <;> simp [w]

#print axioms batch_of_large_distances
end VolumePaper.MultiEnd
