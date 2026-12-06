import VolumePaper.FixedEndDraws
import VolumePaper.UniversalAttainment
import VolumePaper.MatchedOrbit

namespace VolumePaper.FixedEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators

/-- A head embedding in any positive physical spectrum gives the normalized
Parseval head and the exact complementary oriented noise used by the finite-spike law. -/
theorem physical_head_tail_split {n r : ℕ} (e : Fin r ↪ Fin n) (v : Fin n → ℝ)
    (hv : ∀ j, 0<v j) (O : Square n) (ho : Orthogonal O) :
    let H := matchedPositions e
    let w := fun j => if j∈H then 0 else v j
    let U := O.submatrix id e
    let T := orientation w O
    let A := diagonal (v ∘ e)
    orientation v O=U*A*Uᵀ+T ∧ Parseval U ∧ Tᵀ=T ∧ T*U=0 ∧
      T.trace=∑ j, w j ∧ (∀ j, 0≤T j j) ∧
      ∀ ε : ℝ, 0<ε → ∀ j, 0<T j j+ε*∑ l, (U j l)^2 := by
  classical
  let H := matchedPositions e
  let w := fun j => if j∈H then 0 else v j
  let U := O.submatrix id e
  let T := orientation w O
  let A := diagonal (v ∘ e)
  have hw j : 0≤w j := by dsimp [w]; split <;> positivity [hv j]
  have hT : T.PosSemidef := (posSemidef_diagonal_iff.mpr hw).mul_mul_conjTranspose_same O
  have hsplit : orientation v O=U*A*Uᵀ+T := by
    ext i j
    let F (l : Fin n) := O i l*v l*O j l
    have cut := Finset.sum_add_sum_compl H F
    change orientation v O i j=(U*A*Uᵀ) i j+orientation w O i j
    rw [pairtail_orient_entry,pairtail_orient_entry,Matrix.mul_apply]
    simp only [A,Matrix.mul_diagonal, U, Matrix.transpose_apply, submatrix_apply,id_eq,
      Function.comp_apply]
    change (∑ l, F l)=(∑ l, F (e l)) + ∑ l, O i l*w l*O j l
    rw [←cut,show (∑ l∈H, F l)=∑ l, F (e l) from by simp [H,matchedPositions]]
    congr 1
    rw [show Hᶜ=univ.filter (fun l => l∉H) by ext; simp, sum_filter]
    apply sum_congr rfl
    intro l _
    by_cases hl : l∈H <;> simp [w,F,hl]
  have torig : T*O=O*diagonal w := by
    change O*diagonal _*Oᵀ*O=_
    rw [Matrix.mul_assoc,show Oᵀ*O=1 from ho,Matrix.mul_one]
  have tu : T*U=0 := by
    ext i j
    change (T*O) i (e j)=0
    rw [torig,Matrix.mul_diagonal]
    simp [w,H,matchedPositions]
  refine ⟨hsplit,compressed_orthogonal_parseval e O ho,hT.isHermitian,tu,
    universal_trace_orientation _ _ ho,fun _ => hT.diag_nonneg,?_⟩
  intro ε hε i
  change 0<T i i+ε*∑ j, (U i j)^2
  have hn := show 0≤T i i from hT.diag_nonneg
  by_cases h : ∀ j, U i j=0
  · have hh := congrArg (fun M : Square n => M i i) hsplit
    change orientation v O i i=(U*A*Uᵀ) i i+T i i at hh
    have h0 : (U*A*Uᵀ) i i=0 := by simp [Matrix.mul_apply,A,h]
    rw [h0,zero_add] at hh
    have hp : 0<orientation v O i i := (orientation_posDef v hv O ho).diag_pos
    simpa [h,←hh] using hp
  · push Not at h
    obtain ⟨j,hj⟩ := h
    have hs := (sq_pos_of_ne_zero hj).trans_le (single_le_sum (s := univ)
      (fun j _ => sq_nonneg (U i j)) (mem_univ j))
    exact add_pos_of_nonneg_of_pos hn (mul_pos hε hs)

end VolumePaper.FixedEnd
