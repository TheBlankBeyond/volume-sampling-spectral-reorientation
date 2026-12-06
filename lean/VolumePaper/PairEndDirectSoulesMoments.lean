import VolumePaper.PairEndDirectSoulesOrbit

namespace VolumePaper.PairEnd
open Matrix Finset VolumePaper.Model VolumePaper.PairTail
open scoped BigOperators Classical
noncomputable section

/-- Exact normalized tail moments on two physical rows, also valid on a
single row. Only the distinguished leading eigenvalue changes in the
auxiliary covariance. -/
theorem normalized_tail_dot {n : ℕ} (v : Fin n → ℝ) (O : Square n) (k : Fin n) (b : ℝ)
    (pos : ∀i,0<O i k) (i j : Fin n) :
    let w := fun a => if a=k then 0 else v a
    let aux := fun a => if a=k then b else v a
    let L := fun i a => O i a/O i k
    (∑a,w a*L i a*L j a)=orientation aux O i j/(O i k*O j k)-b := by
  let w := fun a => if a=k then 0 else v a
  let aux := fun a => if a=k then b else v a
  let L := fun i a => O i a/O i k
  have den : 0<O i k*O j k := mul_pos (pos _) (pos _)
  have each (a) : O i a*aux a*O j a=
      (O i k*O j k)*(w a*L i a*L j a)+(if k=a then (O i k*O j k)*b else 0) := by
    by_cases e : k=a
    · subst a;simp [aux,w,L,(pos i).ne',(pos j).ne'];ring
    · simp only [w,aux,L,if_neg e,if_neg (Ne.symm e)]
      field_simp [(pos i).ne',(pos j).ne'];ring
  change (∑a,w a*L i a*L j a)=orientation aux O i j/(O i k*O j k)-b
  rw [pairtail_orient_entry]
  simp_rw [each,sum_add_distrib,←mul_sum,sum_ite_eq,mem_univ,if_true]
  field_simp [den.ne',(pos i).ne',(pos j).ne'];ring

/-- The midpoint, half difference and cross moment of two equal-norm
normalized observations. -/
theorem equal_norm_pair_moments {n : ℕ} (v L R : Fin n → ℝ) (N Z : ℝ)
    (left : (∑j,v j*(L j)^2)=N) (right : (∑j,v j*(R j)^2)=N)
    (cross : (∑j,v j*L j*R j)=Z) :
    let m := fun j => (L j+R j)/2
    let d := fun j => (L j-R j)/2
    (∑j,v j*(m j)^2)=(N+Z)/2 ∧ (∑j,v j*(d j)^2)=(N-Z)/2 ∧ (∑j,v j*m j*d j)=0 := by
  have s (x y : ℝ) :
      (∑j,v j*(x*L j+y*R j)^2)=(x^2+y^2)*N+2*x*y*Z := by
    have ee j : v j*(x*L j+y*R j)^2=x^2*(v j*(L j)^2)+y^2*(v j*(R j)^2)+2*x*y*(v j*L j*R j) := by ring
    simp_rw [ee,sum_add_distrib,←mul_sum,left,right,cross];ring
  constructor
  · convert s (1/2) (1/2) using 1
    · apply sum_congr rfl;intro j _;ring
    · ring
  constructor
  · convert s (1/2) (-1/2) using 1
    · apply sum_congr rfl;intro j _;ring
    · ring
  · have term j : v j*((L j+R j)/2)*((L j-R j)/2)=(1/4)*(v j*(L j)^2)-(1/4)*(v j*(R j)^2) := by ring
    simp_rw [term,sum_sub_distrib,←mul_sum,left,right,sub_self]

/-- Distinct physical rows of an orthogonal orientation cannot become
identical after dividing each row by its positive leading component. -/
theorem normalized_rows_separate {n : ℕ} (O : Square n) (ho : Orthogonal O) (k : Fin n)
    (pos : ∀i,0<O i k) (i j : Fin n) (ne : i≠j) :
    ∃z,z≠k ∧ O i z/O i k≠O j z/O j k := by
  by_contra! h
  have all z : O i z/O i k=O j z/O j k := by
    by_cases e : z=k
    · subst z;simp [(pos _).ne']
    · exact h z e
  let c := O i k/O j k
  have sc z : O i z=c*O j z := by
    have e := all z
    field_simp [(pos i).ne',(pos j).ne'] at e
    dsimp [c];rw [div_mul_eq_mul_div,eq_div_iff (pos j).ne']; linarith only [e]
  have row : O*Oᵀ=1 := mul_eq_one_comm.mp ho
  have zero := congrFun (congrFun row i) j
  have one := congrFun (congrFun row j) j
  change (∑z,O i z*O j z)=(1 : Square n) i j at zero
  change (∑z,O j z*O j z)=(1 : Square n) j j at one
  rw [Matrix.one_apply_ne ne] at zero
  rw [Matrix.one_apply_eq] at one
  simp_rw [sc,mul_assoc,←mul_sum,one,mul_one] at zero
  exact (div_pos (pos _) (pos _)).ne' zero

end
end VolumePaper.PairEnd

