import VolumePaper.PairTailSpectralData
import Mathlib.Tactic.LinearCombination

namespace VolumePaper.FixedEnd.PairLocal
open Matrix VolumePaper.Model VolumePaper.PairTail

set_option maxHeartbeats 900000

attribute [local simp] Matrix.cons_val_two Matrix.vecHead Matrix.vecTail

def twoMinor (K : Square 3) (i j : Fin 3) : ℝ := K i i*K j j-K i j*K j i

/-- A genuine three-dimensional spectral rotation that gives the first
diagonal d and places the eigenvalue v in the antisymmetric direction. -/
theorem symmetric_head_orbit {u v c d : ℝ} (lo : c<d) (hi : d<u) :
    ∃ Q : Square 3,Orthogonal Q ∧
      let K := orientation ![u,v,c] Q
      (∀ i,K i i=if i=0 then d else (u+v+c-d)/2) ∧
      ∀ i j : Fin 3,i≠j → twoMinor K i j =
        if i=0 ∨ j=0 then (u*c+v*d)/2 else v*(u+c-d) := by
  let a := Real.sqrt ((d-c)/(u-c))
  let b := Real.sqrt ((u-d)/(u-c))
  let R := Real.sqrt (1/2)
  have uc : 0<u-c := by linarith
  have A : a^2=(d-c)/(u-c) := Real.sq_sqrt (div_nonneg (by linarith) uc.le)
  have B : b^2=(u-d)/(u-c) := Real.sq_sqrt (div_nonneg (by linarith) uc.le)
  have R2 : R^2=1/2 := Real.sq_sqrt (by norm_num)
  have ab : a^2+b^2=1 := by rw [A,B]; field_simp [uc.ne']; ring
  have D : u*a^2+c*b^2=d := by rw [A,B]; field_simp [uc.ne']; ring
  let t := u*b^2+c*a^2
  let w := (u-c)*a*b
  have tval : t=u+c-d := by
    dsimp [t]
    nlinarith only [D,congrArg (fun x : ℝ => u*x) ab,congrArg (fun x : ℝ => c*x) ab]
  have det : d*t-w^2=u*c := by
    rw [←D]
    simp only [t,w]
    calc
      _ = u*c*(a^2+b^2)^2 := by ring
      _ = _ := by rw [ab]; ring
  let Q : Square 3 := !![a,0,b; b*R,R,-a*R; b*R,-R,-a*R]
  have ho : Orthogonal Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,Q,Matrix.one_apply] <;>
      nlinarith only [ab,R2,congrArg (fun x : ℝ => a^2*x) R2,congrArg (fun x : ℝ => b^2*x) R2,
        congrArg (fun x : ℝ => a*b*x) R2]
  let K := orientation ![u,v,c] Q
  let H : Square 3 := !![d,R*w,R*w; R*w,(t+v)/2,(t-v)/2; R*w,(t-v)/2,(t+v)/2]
  have val : K=H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [K,H,Q,pairtail_orient_entry,Fin.sum_univ_three,t,w] <;>
      nlinarith only [D,R2,congrArg (fun x : ℝ => v*x) R2,
        congrArg (fun x : ℝ => c*a^2*x) R2,congrArg (fun x : ℝ => u*b^2*x) R2]
  refine ⟨Q,ho,?_,?_⟩
  · intro i
    change K i i=_
    rw [val]
    fin_cases i <;> norm_num [H,tval] <;> ring
  · intro i j ij
    change twoMinor K i j=_
    rw [val]
    have p := congrArg (fun x : ℝ => w^2*x) R2
    fin_cases i <;> fin_cases j <;> first | exact False.elim (ij rfl) |
      (norm_num [twoMinor,H] <;> nlinarith only [det,p,congrArg (fun x : ℝ => v*x) tval])

end VolumePaper.FixedEnd.PairLocal

