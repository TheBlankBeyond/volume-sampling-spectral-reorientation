import VolumePaper.PairEndDirectBasicMerits
import VolumePaper.UniversalAttainment

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

def tiltedRows {m : ℕ} (u w : ℝ) (Q : Square (m+1)) : Square (m+2) :=
  Fin.cases (Fin.cases w (Fin.cases (-u) (fun _ => 0)))
    (fun i => Fin.cases (Q i 0*u) (Fin.cases (Q i 0*w) (fun j => Q i j.succ)))

/-- The common orthogonal orientation for the tilted pivot. Its inverse
covariance compressed away from the pivot has exactly the tilted scalar
and every preceding tail eigenvalue, in the selected suffix orientation. -/
theorem tilted_rows_precision {m : ℕ} (u w : ℝ) (nn : u^2+w^2=1) (Q : Square (m+1))
    (hq : Orthogonal Q) (v : Fin (m+2) → ℝ) (vp : ∀i,0<v i) :
    let O := tiltedRows u w Q
    let d := Fin.cons (u^2/(v 0)+w^2/(v 1)) (fun j : Fin m => (v j.succ.succ)⁻¹)
    Orthogonal O ∧ ((orientation v O)⁻¹).submatrix Fin.succ Fin.succ=orientation d Q := by
  have row : Q*Qᵀ=1 := mul_eq_one_comm.mp hq
  have first (i j : Fin (m+1)) : Q i 0*Q j 0+∑k : Fin m,Q i k.succ*Q j k.succ=(1 : Square (m+1)) i j := by
    have h := congrFun (congrFun row i) j
    simpa only [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ] using h
  let O := tiltedRows u w Q
  have orth : Orthogonal O := by
    apply mul_eq_one_comm.mp
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · simp [O,tiltedRows,Matrix.mul_apply,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ]
      nlinarith only [nn]
    · simp [O,tiltedRows,Matrix.mul_apply,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,Matrix.one_apply,
        (Fin.succ_ne_zero j).symm]
      ring
    · simp [O,tiltedRows,Matrix.mul_apply,Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,Matrix.one_apply]
      ring
    · simp only [O,tiltedRows,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ,
        Fin.cases_zero,Fin.cases_succ,Matrix.one_apply,Fin.succ_inj]
      have ff := first i j
      rw [Matrix.one_apply] at ff
      nlinarith only [ff,congrArg (fun z => Q i 0*Q j 0*z) nn]
  refine ⟨orth,?_⟩
  rw [inverse_orientation O orth v (fun i => (vp i).ne')]
  ext i j
  simp only [submatrix_apply,pairtail_orient_entry,Fin.sum_univ_succ,O,tiltedRows,Fin.cases_zero,
    Fin.cases_succ,Fin.cons_zero,Fin.cons_succ]
  change (Q i 0*u)*(v 0)⁻¹*(Q j 0*u)+((Q i 0*w)*(v 1)⁻¹*(Q j 0*w)+_) =
    (Q i 0)*(u^2/(v 0)+w^2/(v 1))*(Q j 0)+_
  simp only [div_eq_mul_inv]
  ring

end
end VolumePaper.PairEnd

